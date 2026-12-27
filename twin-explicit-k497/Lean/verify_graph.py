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
target='StandardProblem.gap2_497_both'
assert rows[lookup[target]][0]=='theorem'
C=closure([lookup[target]])
assert axioms(C)==expected
required={'EHReflect.Resolution.K497Integration.K497_closed','StandardProblem.ThetaAt','StandardProblem.PsiAt','EHReflect.GapTwo','StandardProblem.BothSides','StandardProblem.AllEvenNear','StandardProblem.strengthen','EHReflect.GoodBase','EHReflect.Resolution.K497Integration.K497_closed_from_bills'}
assert not required-{rows[i][2] for i in C}, required-{rows[i][2] for i in C}
print('Graph nodes',len(rows),'project',len(proj),'target closure',len(C),'project ancestors',len(C&proj))
print('Graph SHA256',hashlib.sha256(p.read_bytes()).hexdigest())
print('GRAPH PASS')
