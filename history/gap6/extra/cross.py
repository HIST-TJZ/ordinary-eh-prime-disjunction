#!/usr/bin/env python3
"""Optional external checks. Start in Lean/ after lake build EHReflect.
See reports/16_固定层级版复核.md. This script never edits the proof or tools."""
import argparse, hashlib, json, os, resource, subprocess
from pathlib import Path

TARGETS = [
    "EHReflect.prime_disjunction",
    "EHReflect.explicit_prime_disjunction",
    "EHReflect.explicit_central_pair",
    "EHReflect.mangoldt_prime_disjunction",
    "EHReflect.mangoldt_central_pair",
    "EHReflect.ordinary_iff_mangoldt",
    "StandardProblem.theta_gap_or_sums",
    "StandardProblem.psi_gap_or_sums",
    "StandardProblem.theta_central",
    "StandardProblem.psi_central",
    "StandardProblem.equivalence",
    "EHReflect.Resolution.fixed_resolution",
    "EHReflect.Resolution.refutation",
    "EHReflect.Resolution.from_boards",
    "EHReflect.Resolution.eventually_of_refutes",
    "EHReflect.Resolution.result_at_index",
    "EHReflect.Resolution.fixed_result",
    "EHReflect.Resolution.fixed_theta",
    "EHReflect.Resolution.fixed_psi"
]
EXTRA = "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight Char.ofNat String.mk".split()
BITWISE = set("""Nat.bitwise Nat.bitwise._unary Nat.bitwise._unary.proof_1
Nat.bitwise._unary.proof_2 Nat.bitwise_rec_lemma Nat.land Nat.lor
Nat.shiftLeft Nat.shiftLeft.match_1 Nat.shiftRight Nat.xor""".split())
AX = ["propext", "Classical.choice", "Quot.sound"]
SHOW = [
    "StandardProblem.GapOrSums",
    "StandardProblem.CentralPair",
    "StandardProblem.ThetaAt",
    "StandardProblem.PsiAt",
    "StandardProblem.FixedResult",
    "EHReflect.Resolution.exponent"
]
REV = {
    "lean4lean": "c0273e3c2de46a7de695fca618376a5b9aa84489",
    "lean4export": "aca5d120d25d9ae14436f96c0732497f11f3931e",
    "nanoda": "36bb426e59374ad8251cda2bfdc97d4ab9281ad3",
}
HASH="023f272aa9952ed26af9e114e0ae66fd6971d3e027c0b3d28a038606c233806f"
GRAPH=Path(__file__).resolve().parents[1]/"reports/dependencies.tsv"

def require(b,why):
    if not b:
        raise SystemExit(why)

def capture(*args):
    return subprocess.check_output(args,text=True).strip()

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for x in iter(lambda: f.read(1<<20),b""):
            h.update(x)
    return h.hexdigest()

def tool(key,path):
    root=Path(path).resolve()
    require(capture("git","-C",root,"rev-parse","HEAD")==REV[key], "Wrong HEAD: "+key)
    require(not capture("git","-C",root,"status","--porcelain","--untracked-files=no"),
            "Modified checkout: "+key)
    binary=(root/"target/release/nanoda_bin" if key=="nanoda"
            else root/".lake/build/bin"/key)
    require(binary.is_file(), "Build tool first: "+key)
    print("TOOL", key, REV[key], "binary sha256",digest(binary),flush=True)
    return binary

def graph():
    require(digest(GRAPH)==HASH,"Unexpected graph. Verify check.py first.")
    data,idx={},{}
    with GRAPH.open() as f:
        next(f)
        for line in f:
            i,k,m,n,ds=line.rstrip("\n").split("\t")
            idx[n]=int(i)
            data[int(i)]=(k,m,n,list(map(int,filter(None,ds.split(",")))))
    project={n for k,m,n,d in data.values() if m=="EHReflect" or m.startswith("EHReflect.")}
    thms={n for k,m,n,d in data.values() if k=="theorem" and n in project}
    todo=[idx[n] for n in TARGETS]
    reachable=set()
    while todo:
        i=todo.pop()
        if i not in reachable:
            reachable.add(i)
            todo.extend(data[i][3])
    core={data[i][2] for i in reachable}
    require((len(idx),len(project),len(thms),len(core))==(46105,4355,3142,45334),
            "Unexpected graph counts")
    return set(idx),project,thms,core

def check_lean4lean(path,thms):
    log=path.read_text().splitlines()
    require(not any(x in line for line in log for x in
                    ("PANIC","uncaught exception","lean4lean found a problem")),"lean4lean failed")
    seen={line[15:] for line in log if line.startswith("adding thmDecl ")}
    mods={line[10:] for line in log if line.startswith("replaying EHReflect")}
    root=Path(__file__).resolve().parents[1]/"Lean"
    expected={"EHReflect"}|{"EHReflect."+f.stem for f in (root/"EHReflect").glob("*.lean")}
    require(mods==expected and len(mods)==323,"Different module set")
    require(seen==thms,"Theorem names differ from Replay.lean graph")
    print("LEAN4LEAN MODULE PASS",len(mods),"modules",len(seen),"distinct theorem names",
          "sha256",digest(path),flush=True)

def check_export(path,needed):
    names={0:""}
    decls={}
    with path.open() as f:
        require(next(f).strip()=="2.0.0", "Wrong export format")
        for line in f:
            if line.startswith("#"):
                k,i,*_=line.split()
                n=names[int(i)]
                require(n not in decls,"Duplicate name "+n)
                decls[n]=k
            elif "#NS" in line or "#NI" in line:
                i,k,b,t=line.rstrip("\n").split(" ",3)
                names[int(i)]=(names[int(b)]+"."+t).lstrip(".")
    require(set(decls)==needed|BITWISE,"Export name mismatch")
    require({n for n,k in decls.items() if k=="#AX"}==set(AX), "Unexpected axioms")
    require(all(decls[n]=="#THM" for n in TARGETS),"Missing root theorem")
    print("EXPORT PASS",len(needed),"dependencies +",len(BITWISE),
          "additional Nat declarations", "sha256",digest(path),flush=True)
    return len(decls)

def run_rust(exporter,checker,out,imports,needed):
    target=out/"proof.export"
    errors=out/"export.log"
    with target.open("wb") as fp, errors.open("wb") as err:
        subprocess.run([exporter,"EHReflect","--"]+EXTRA+imports,
                       stdout=fp,stderr=err,check=True)
    require(not errors.stat().st_size,"Nonempty export.log")
    n=check_export(target,needed)
    opts=dict(export_file_path="proof.export",use_stdin=False,
              permitted_axioms=AX,unpermitted_axiom_hard_error=True,nat_extension=True,
              string_extension=True,pp_declars=SHOW+TARGETS,pp_output_path="terms.txt",
              pp_to_stdout=False,pp_options=dict(explicit=False,proofs=False,indent=2,width=106),
              print_success_message=True)
    (out/"terms.txt").touch()
    (out/"check.json").write_text(json.dumps(opts,indent=2)+"\n")
    with (out/"nanoda.log").open("wb") as fp:
        subprocess.run([checker,"check.json"],cwd=out,stdout=fp,stderr=subprocess.STDOUT,check=True)
    summary=(out/"nanoda.log").read_text()
    require("Checked "+str(n)+" declarations with no errors" in summary,"Unexpected nanoda result")
    print(summary.strip(),flush=True)
    print("Pretty-printed statements sha256",digest(out/"terms.txt"),flush=True)

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--out",required=True,help="a new output directory")
    p.add_argument("--lean4lean",help="path to built git checkout")
    p.add_argument("--lean4export",help="path to built git checkout")
    p.add_argument("--nanoda",help="path to built git checkout")
    p.add_argument("--focused",action="store_true",help="export only the 19 roots and auxiliary primitives")
    a=p.parse_args()
    require(bool(a.lean4export)==bool(a.nanoda) and (a.nanoda or a.lean4lean),
            "Select --lean4lean and/or both --lean4export and --nanoda")
    require("version 4.19.0," in capture("lean","--version"),"Use Lean 4.19.0 on PATH")
    require(os.environ.get("LEAN_PATH"),"Use lake env or supply LEAN_PATH explicitly")
    soft,hard=resource.getrlimit(resource.RLIMIT_STACK)
    if soft!=resource.RLIM_INFINITY and soft < 65536*1024:
        resource.setrlimit(resource.RLIMIT_STACK,(65536*1024,hard))
    os.environ.setdefault("RUST_MIN_STACK","134217728")
    os.environ["LEAN_NUM_THREADS"]="2"
    data,project,thms,core=graph()
    out=Path(a.out).resolve()
    out.mkdir(exist_ok=False,parents=True)
    if a.nanoda:
        run_rust(tool("lean4export",a.lean4export),tool("nanoda",a.nanoda),out,
                 TARGETS if a.focused else sorted(project),core if a.focused else data)
    if a.lean4lean:
        path=out/"lean4lean.log"
        os.environ["LEAN_NUM_THREADS"]="1"
        with path.open("wb") as fp:
            subprocess.run([tool("lean4lean",a.lean4lean),"--verbose","EHReflect"],
                           stdout=fp,stderr=subprocess.STDOUT,check=True)
        check_lean4lean(path,thms)
    print("SELECTED EXTERNAL CHECKS PASS",flush=True)

if __name__=="__main__":
    main()
