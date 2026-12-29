import sys,hashlib
from pathlib import Path
p=Path(sys.argv[1]);rows={};lookup={}
with p.open() as f:
 assert next(f).rstrip('\n')=='id\tkind\tmodule\tname\tdirect_dependencies'
 for line in f:
  i,k,m,n,d=line.rstrip('\n').split('\t')
  i=int(i);assert i not in rows and n not in lookup
  rows[i]=k,m,n,tuple(map(int,d.split(','))) if d else ()
  lookup[n]=i
proj={i for i,(k,m,n,d) in rows.items() if m=='EHReflect' or m.startswith('EHReflect.') or m in {'K497PositiveFine', 'K497DContract', 'K497LocalActual', 'K497Weighted', 'K497SuperSolution', 'K497DBarrier', 'K497Monomial', 'K497DWeighted', 'K497BadMass', 'K497LocalSide', 'K497Moment', 'Calibrate51', 'PositiveBridge', 'K497Contract'}}
assert proj and not any(rows[i][0]=='axiom' for i in proj)
def closure(S):
 S=list(S);ans=set()
 while S:
  i=S.pop()
  if i not in ans:ans.add(i);S.extend(rows[i][3])
 return ans
def axioms(S):return {rows[i][2] for i in S if rows[i][0]=='axiom'}
expected={'propext','Classical.choice','Quot.sound'}
total=closure(proj)
assert total==set(rows)
assert axioms(total)==expected
target='EHReflect.Arithmetic.Frozen91.fixed_gap2_91'
target2='EHReflect.Arithmetic.Frozen91.eventual_not_bad91'
assert len(rows)==68996 and len(proj)==17174
assert rows[lookup[target]][0]=='theorem' and rows[lookup[target2]][0]=='theorem'
C=closure([lookup[target]])
C2=closure([lookup[target2]])
assert len(C)==60501 and len(C2)==60207 and C2-C == {lookup[target2]}
assert axioms(C)==expected and axioms(C2)==expected
required={'EHReflect.Arithmetic.Frozen91.eventual_not_bad_from_ref91','EHReflect.Arithmetic.Frozen91.fixed_gap2_from_ref91','EHReflect.MaskFourier91.frozen_reference_cap','EHReflect.Arithmetic.Frozen91.local_contradiction91','EHReflect.Arithmetic.Frozen91.both_deficit_actual91','EHReflect.Arithmetic.Frozen91.opponent_actual91','StandardProblem.ThetaAt','StandardProblem.PsiAt','EHReflect.EHAt','EHReflect.GapTwo','EHReflect.Goldbach','StandardProblem.BothSides','StandardProblem.AllEvenNear','StandardProblem.strengthen','EHReflect.GoodBase','EHReflect.Resolution.thresholdAt_level'}
assert not required-{rows[i][2] for i in C}, required-{rows[i][2] for i in C}
assert 'EHReflect.MaskFourier91.frozen_reference_cap' in {rows[i][2] for i in C2}
print('Graph nodes',len(rows),'project',len(proj),'fixed root closure',len(C),'project ancestors',len(C&proj),'eventual root closure',len(C2),'axioms',sorted(axioms(total)))
print('Graph SHA256',hashlib.sha256(p.read_bytes()).hexdigest())
print('GRAPH PASS')
