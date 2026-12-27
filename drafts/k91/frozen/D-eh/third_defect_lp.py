from fractions import Fraction as F
from itertools import combinations_with_replacement
from collections import defaultdict
import scipy.sparse as sp
from scipy.optimize import linprog
import numpy as np
def grade(w):return len(w)+sum(w)
def parts(n,kmin=1):
 if n==0:yield ();return
 for i in range(kmin,n+1):
  for r in parts(n-i,i):yield (i-1,)+r
marks={'f':0,'e':1,'gs':1,'gd':2}
def words(k,N):
 m=marks[k];ans=set()
 for g in range(max(1,m),N+1):
  if m==0:ans.update(parts(g))
  elif m==1:
   for a in range(g):
    for r in parts(g-a-1):ans.add((a,)+r)
  else:
   for a in range(g-1):
    for b in range(a,g-a-1):
     for r in parts(g-a-b-2):ans.add((a,b)+r)
 return sorted(ans)
def canon(k,w):
 m=marks[k]
 return k,tuple(sorted(w[:m]))+tuple(sorted(w[m:]))
def split(k,w,i,j):
 x=w[i];m=marks[k]
 # keep marked original coordinate on first child, second added to tail
 if i<m: return w[:i]+(j,)+w[i+1:]+(x-1-j,)
 return w[:i]+(j,x-1-j)+w[i+1:]
def run(N,mode='exact'):
 lim={'f':N,'e':N-1,'gs':N-2,'gd':N-2}
 vs=[(k,w) for k in lim for w in words(k,lim[k])];ix={v:i for i,v in enumerate(vs)}
 eq=[];ub=[]
 def row(ts):
  x=defaultdict(F)
  for c,k,w in ts:x[ix[canon(k,w)]]+=c
  return dict((i,c) for i,c in x.items() if c)
 eq.append(row([(1,'f',(0,))]))
 for k,w in vs:
  n=grade(w);m=marks[k]
  if n<lim[k]:
   eq.append(row([(-1,k,w)]+[(F(x+1,n),k,w[:i]+(x+1,)+w[i+1:]) for i,x in enumerate(w)]))
  for i,x in enumerate(w):
   if x==0:continue
   ts=[(-1,k,w)]+[(F(1,x),k,split(k,w,i,j)) for j in range(x)]
   cc=F(n-1,x)
   if k=='f':
    eq.append(row(ts+[(-cc,'e',(x-1,)+w[:i]+w[i+1:])]))
   elif k=='e':
    if i==0:eq.append(row(ts+[(-cc,'gs',(x-1,)+w[1:])]))
    else:eq.append(row(ts+[(-cc,'gd',(w[0],x-1)+w[1:i]+w[i+1:])]))
   elif mode=='exact':eq.append(row(ts))
   else:
    rr=row(ts);ub.append((rr,cc));ub.append(({i:-c for i,c in rr.items()},cc))
 def mat(rows):
  i=[];j=[];v=[]
  for r,rr in enumerate(rows):
   for c,a in rr.items():i.append(r);j.append(c);v.append(float(a))
  return sp.csr_matrix((v,(i,j)),shape=(len(rows),len(vs)))
 obj=np.zeros(len(vs));obj[ix[('f',(2,2,2))]]=1
 res=linprog(obj,A_eq=mat(eq),b_eq=np.zeros(len(eq)),A_ub=mat([r for r,b in ub]) if ub else None,b_ub=np.array([float(b) for r,b in ub]) if ub else None,bounds=[(None,None)]*len(vs),method='highs')
 print(N,mode,'variables',len(vs),'eq',len(eq),'ub',len(ub),'status',res.status,'objective',res.fun,flush=True)
 if res.success:
  # rationalize and check dual exact
  d=[F(float(x)).limit_denominator(10**9) for x in res.eqlin.marginals]
  e=[F(float(x)).limit_denominator(10**9) for x in res.ineqlin.marginals]
  if any(x>0 for x in e):print('bad sign');return
  out=defaultdict(F)
  for c,r in zip(d,eq):
   if c:
    for i,v in r.items():out[i]+=c*v
  for c,(r,b) in zip(e,ub):
   if c:
    for i,v in r.items():out[i]+=c*v
  target=ix[('f',(2,2,2))]
  good=all(v==(1 if i==target else 0) for i,v in out.items()) and out[target]==1
  print('exact dual',good,'cap',-sum(c*b for c,(r,b) in zip(e,ub)),flush=True)
if __name__=='__main__':
 for N in (9,10,11):
  run(N,'exact');run(N,'bounded')
