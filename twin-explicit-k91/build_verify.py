#!/usr/bin/env python3
"""Portable clean build, exact preflight and independent all-declaration replay."""
import argparse, hashlib, json, os, pathlib, re, subprocess, sys, time
P=pathlib.Path(__file__).resolve().parent
a=argparse.ArgumentParser(); a.add_argument('--lean',required=True); a.add_argument('--mathlib',required=True); a.add_argument('--output'); a.add_argument('--preflight-only',action='store_true'); a.add_argument('--existing-objects',help='Optional exact receipt-verified original object tree; skips compile but NOT kernel replay'); q=a.parse_args()
L=pathlib.Path(q.lean).resolve(); M=pathlib.Path(q.mathlib).resolve()
def h(f):
    x=hashlib.sha256()
    with f.open('rb') as src:
        for b in iter(lambda:src.read(1024*1024),b''):x.update(b)
    return x.hexdigest()
def read(p):return json.loads(p.read_text())
def check(v,msg):
    if not v:raise RuntimeError(msg)
def cmd(args):return subprocess.check_output(args,text=True).strip()
T=read(P/'toolchain/environment.json'); A=read(P/'audit/result.json'); manifest=read(P/'source-manifest.json')
check(h(P/'source-manifest.json')==A['source_manifest_sha256'],'manifest hash')
check(cmd([str(L),'--version'])==T['lean_version'] and h(L)==T['lean_binary_sha256'],'pinned Lean mismatch')
check(cmd(['git','-C',str(M),'rev-parse','HEAD'])==T['mathlib_revision'],'Mathlib revision')
check(not cmd(['git','-C',str(M),'status','--porcelain']),'Mathlib dirty')
check(h(M/'lake-manifest.json')==T['lake_manifest_sha256'],'lake manifest')
for p in T['packages']:
    d=M/'.lake/packages'/p['name']
    check(cmd(['git','-C',str(d),'rev-parse','HEAD'])==p['revision'] and not cmd(['git','-C',str(d),'status','--porcelain']),'package '+p['name'])
ext=P/'toolchain/external-objects.json'
check(h(ext)==T['external_object_manifest_sha256'],'external manifest')
for r in read(ext):
    rel=pathlib.Path(r['path']);check(rel.parts[0]=='mathlib4','unexpected external prefix')
    f=M/pathlib.Path(*rel.parts[1:])
    check(f.is_file() and f.stat().st_size==r['bytes'] and h(f)==r['sha256'],'external object '+str(rel))
paths=[M/'.lake/build/lib/lean']+[M/'.lake/packages'/p['name']/'.lake/build/lib/lean' for p in T['packages'] if p['object_root_exists']]
check(all(p.is_dir() for p in paths),'external root missing')
seen=set(); extnames=set(manifest['external_imports']); fp={}
extfp=hashlib.sha256((T['lean_binary_sha256']+T['lake_manifest_sha256']+T['external_object_manifest_sha256']).encode()).hexdigest()
for m in manifest['modules']:
    f=P/'source'/m['path'];check(h(f)==m['sha256'],'source '+m['module'])
    imports=[d for line in f.read_text().splitlines() if line.startswith('import ') for d in line.split()[1:]]
    check(imports==m['imports'] and all(d in seen or d in extnames for d in imports),'import '+m['module'])
    v=hashlib.sha256((extfp+'\n'+m['sha256']+'\n'+'\n'.join(d+':'+fp.get(d,extfp) for d in imports)).encode()).hexdigest()
    check(v==m['recursive_fingerprint'],'recursive fingerprint '+m['module']);fp[m['module']]=v;seen.add(m['module'])
check(len(seen)==1300 and manifest['root'] in seen,'module count')
if q.existing_objects:
    O=pathlib.Path(q.existing_objects).resolve()
    for m in manifest['modules']:
        f=O/pathlib.Path(m['path']).with_suffix('.olean')
        check(h(f)==m['verified_object_sha256'],'object receipt '+m['module'])
    check(len(list(O.rglob('*.olean')))==1300,'unexpected object set')
print('PREFLIGHT PASS: pinned toolchain, 6646 external objects, 1300 source fingerprints'+(', 1300 exact object receipts' if q.existing_objects else ''),flush=True)
if q.preflight_only:sys.exit(0)
check(q.output is not None,'--output required')
R=pathlib.Path(q.output).resolve();R.mkdir(parents=True,exist_ok=False)
if not q.existing_objects:O=R/'objects';O.mkdir()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[O]+paths)),PATH=str(L.parent)+os.pathsep+os.environ.get('PATH',''))
def check_run(args, log, cwd):
    with log.open('x') as out:
        ret=subprocess.run(args,env=env,cwd=cwd,stdout=out,stderr=subprocess.STDOUT).returncode
    txt=log.read_text(errors='replace')
    check(ret==0 and not re.search(r'(^|: )(error:|PANIC)|sorryAx|declaration uses .sorry.|uncaught exception',txt,re.M|re.I),'failed '+str(log))
    return txt
if not q.existing_objects:
    logs=R/'logs';logs.mkdir()
    with (R/'receipts.jsonl').open('x') as receipts:
        for i,m in enumerate(manifest['modules'],1):
            f=P/'source'/m['path'];out=O/pathlib.Path(m['path']).with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
            t=time.monotonic();log=logs/(m['module']+'.log')
            check_run([str(L),'-j1','--root='+str(P/'source'),'-o',str(out),str(f)],log,P/'source')
            r=dict(module=m['module'],source_sha256=m['sha256'],object_sha256=h(out),log_sha256=h(log),seconds=time.monotonic()-t)
            receipts.write(json.dumps(r)+'\n');receipts.flush();print('COLD PASS',i,1300,m['module'],flush=True)
check_run([str(L),'-j1',str(P/'audit/FinalStatementAudit.lean')],R/'statement.log',R)
txt=check_run([str(L),'-j1','--run',str(P/'audit/Replay.lean'),'all','graph'],R/'replay.log',R)
check('REPLAY PASS' in txt,'replay result missing')
txt=check_run([sys.executable,str(P/'audit/verify_graph.py'),str(R/'dependencies.tsv')],R/'graph.log',R)
check('GRAPH PASS' in txt,'graph result missing')
print('REPLAY PASS + GRAPH PASS',flush=True)
