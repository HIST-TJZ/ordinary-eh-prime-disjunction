#!/usr/bin/env python3
"""Compile every module from source in topological order and audit the kernel dependencies."""
import json, sys, os, subprocess, re, pathlib, shutil, tempfile, concurrent.futures, hashlib
root=pathlib.Path(__file__).resolve().parent
os.chdir(root)
lean=shutil.which('lean')
if lean is None:sys.exit('Install Lean 4.19.0 or put its bin directory on PATH.')
def capture(command, cwd=root):
    return subprocess.check_output(command, cwd=cwd, text=True).strip()
version=capture([lean,'--version'])
print(version,flush=True)
if 'version 4.19.0,' not in version or 'commit 6caaee842e94' not in version:sys.exit('Wrong Lean version')
rev='c44e0c8ee63ca166450922a373c7409c5d26b00b'
if 'MATHLIB_DIR' in os.environ:
    mathlib = pathlib.Path(os.environ['MATHLIB_DIR']).resolve()
    packages = mathlib / '.lake/packages'
else:
    packages = root / '.lake/packages'
    mathlib = packages / 'mathlib'
if not mathlib.exists():
    sys.exit('Run lake update and lake exe cache get first, or set MATHLIB_DIR.')
def check_git(path, expected):
    if capture(['git','rev-parse','HEAD'],path) != expected:
        sys.exit('Unexpected revision for ' + path.name)
    if capture(['git','status','--porcelain','--untracked-files=no'],path):
        sys.exit('Modified checkout ' + path.name)
check_git(mathlib, rev)
print('mathlib', rev, flush=True)
paths = [mathlib / '.lake/build/lib/lean']
manifest = json.loads((mathlib/'lake-manifest.json').read_text())
for dep in sorted(manifest['packages'], key=lambda d:d['name']):
    path = packages / dep['name']
    check_git(path,dep['rev'])
    print('dependency',dep['name'],dep['rev'],flush=True)
    paths.append(path / '.lake/build/lib/lean')
for name in ['check.py','verify_graph.py','Audit.lean','CompilerAudit.lean','Replay.lean','lakefile.toml','lean-toolchain']:
    print('CHECKER',name,'sha256',hashlib.sha256(pathlib.Path(name).read_bytes()).hexdigest(),flush=True)
def checked_output(res, marker, label):
    out = (res.stdout + res.stderr).strip()
    print(out,flush=True)
    if res.returncode or marker not in out or re.search(r'PANIC|sorryAx|uncaught exception|error:|declaration uses.*sorry',out):
        sys.exit(label + ' failed')
jobs=int(os.environ.get('EH_JOBS','2'))
files={'.'.join(p.with_suffix('').parts):p for p in [pathlib.Path('EHReflect.lean')]+sorted(pathlib.Path('EHReflect').rglob('*.lean'))+[pathlib.Path(n+'.lean') for n in ['Calibrate51', 'K497BadMass', 'K497Contract', 'K497DBarrier', 'K497DContract', 'K497DWeighted', 'K497LocalActual', 'K497LocalSide', 'K497Moment', 'K497Monomial', 'K497PositiveFine', 'K497SuperSolution', 'K497Weighted', 'PositiveBridge']]}
deps={name:set(re.findall(r'^import\s+([\w.]+)\s*$',path.read_text(),re.M)) & files.keys() for name,path in files.items()}
source_manifest=json.loads((root/'source-manifest.json').read_text())
assert set(source_manifest['modules']) | {'EHReflect'} == set(files), 'source manifest module mismatch'
assert hashlib.sha256(files['EHReflect'].read_bytes()).hexdigest()==source_manifest['root_sha256'], 'root source hash mismatch'
for n,x in source_manifest['modules'].items():
    if hashlib.sha256(files[n].read_bytes()).hexdigest()!=x['sha256']:
        sys.exit('Source manifest hash mismatch: '+n)
for name,path in files.items():
    if not deps[name] <= files.keys(): sys.exit(f'unknown import in {name}')
    if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide)\b',re.sub(r'/\-.*?\-/','',path.read_text(), flags=re.S)):sys.exit(f'disallowed token in {name}')
def reach(n):
    seen, stack = set(), [n]
    while stack:
        label = stack.pop()
        if label not in seen:
            seen.add(label)
            stack.extend(deps[label])
    return seen
if reach('EHReflect') != files.keys():sys.exit('Missing root import')
pending, seen = set(files), set()
while pending:
    wave = {n for n in pending if deps[n] <= seen}
    if not wave: sys.exit('Cyclic imports in ' + ','.join(sorted(pending)))
    seen.update(wave)
    pending.difference_update(wave)
with tempfile.TemporaryDirectory(prefix='eh-checked-',dir=root) as tmp:
    env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x) for x in [tmp]+paths),PATH=str(pathlib.Path(lean).resolve().parent)+os.pathsep+os.environ.get('PATH',''))
    def compile_module(name):
        file=files[name]
        dst=pathlib.Path(tmp)/file.with_suffix('.olean')
        dst.parent.mkdir(exist_ok=True,parents=True)
        cmd=[lean,'-j2','-o',str(dst),str(file)]
        result=subprocess.run(cmd,text=True,capture_output=True,env=env)
        return (name,hashlib.sha256(file.read_bytes()).hexdigest(),result)
    built=set()
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while len(built)<len(files):
            todo=sorted(n for n in files if n not in built and deps[n]<=built)
            if not todo:sys.exit('cyclic dependencies')
            for name,sha,result in pool.map(compile_module,todo):
                print('MODULE',name,'sha256',sha,flush=True)
                if result.stdout:print(result.stdout.rstrip(),flush=True)
                if result.stderr:print(result.stderr.rstrip(),flush=True)
                if result.returncode or re.search(r'PANIC|sorryAx|uncaught exception|error:|declaration uses.*sorry',result.stdout+result.stderr):sys.exit(f'failure in {name}')
                built.add(name)
    res = subprocess.run([lean,'-j2','Audit.lean'],text=True,capture_output=True,env=env)
    checked_output(res,'AUDIT PASS','Kernel closure check')
    res = subprocess.run([lean,'-j2','CompilerAudit.lean'],text=True,capture_output=True,env=env)
    checked_output(res,'COMPILER ROOTS PASS','Auxiliary dependency check')
    print('Current checked modules:',len(built),flush=True)
    cmd = [lean,'-s65536','--run',str(root/'Replay.lean'),'all','graph']
    res = subprocess.run(cmd,text=True,capture_output=True,env=env,cwd=tmp)
    checked_output(res,'REPLAY PASS','Empty-kernel replay')
    graph = pathlib.Path(tmp)/'dependencies.tsv'
    res = subprocess.run([sys.executable,'verify_graph.py',str(graph)],text=True,capture_output=True)
    checked_output(res,'GRAPH PASS','Dependency graph')
    standard = root / 'verified-dependencies.tsv'
    if standard.exists() and standard.read_bytes()!=graph.read_bytes():
        sys.exit('The regenerated dependency file differs from the reference.')
    if 'EH_GRAPH_OUT' in os.environ:
        with open(os.environ['EH_GRAPH_OUT'],'xb') as dest:
            dest.write(graph.read_bytes())
    print('VERIFICATION PASS',flush=True)
