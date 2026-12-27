from fractions import Fraction as F
import itertools
import numpy as np
from scipy.optimize import linprog
from collections import defaultdict
def comps(s,r):
 if r==1:yield (s,);return
 for n in range(s+1):
  for t in comps(s-n,r-1):yield (n,)+t
def canonical(kind,w):
 return (kind,tuple(sorted(w)) if kind=='f' else (w[0],)+tuple(sorted(w[1:])))
def words(kind,N):
 return sorted({canonical(kind,w) for r in range(1,N+1) for s in range(N-r+1) for w in comps(s,r)})
import sys;Nmax=int(sys.argv[1]);vs=words('f',Nmax)+words('e',Nmax-1);idx={v:i for i,v in enumerate(vs)}
eq=[];ue=[];kind=[]
def row(terms):
 a=[F(0)]*len(vs)
 for coef,k,w in terms:a[idx[canonical(k,w)]]+=coef
 return a
def grade(w):return len(w)+sum(w)
for k,N in [('f',Nmax),('e',Nmax-1)]:
 eq.append((row([(1,k,(0,))]),F(0)))
 for _,w in words(k,N):
  n=grade(w)
  if n<N: # normalized simplex sum rule
   terms=[(-1,k,w)]
   for i,x in enumerate(w):
    wp=w[:i]+(x+1,)+w[i+1:]
    terms.append((F(x+1,n),k,wp))
   eq.append((row(terms),F(0)))
  for i,x in enumerate(w):
   if x==0:continue
   terms=[(-1,k,w)]
   for j in range(x):
    wp=w[:i]+(j,x-1-j)+w[i+1:]
    terms.append((F(1,x),k,wp))
   c=F(n-1,x)
   if k=='f':
    terms.append((-c,'e',(x-1,)+w[:i]+w[i+1:]))
    eq.append((row(terms),F(0)))
   else:
    a=row(terms);ue.append((a,c*(16 if i==0 else 7000)));ue.append(([-x for x in a],c*(16 if i==0 else 7000)));kind += [i==0,i==0]
obj=row([(-1,'f',(1,1,1))])
res=linprog(np.array(obj,float),A_ub=np.array([x for x,y in ue],float),b_ub=np.array([y for x,y in ue],float),A_eq=np.array([x for x,y in eq],float),b_eq=np.zeros(len(eq)),bounds=[(None,None)]*len(vs),method='highs')
print(res.success,res.message,'vars',len(vs),'eq',len(eq),'ue',len(ue),'raw cap',-res.fun if res.success else None)
if res.success:
 d=[F(float(x)).limit_denominator(1000000) for x in res.eqlin.marginals];e=[F(float(x)).limit_denominator(1000000) for x in res.ineqlin.marginals]
 assert all(x<=0 for x in e)
 assert [sum(d[i]*eq[i][0][j] for i in range(len(eq)))+sum(e[i]*ue[i][0][j] for i in range(len(ue))) for j in range(len(vs))]==obj
 cap=-sum(e[i]*ue[i][1] for i in range(len(ue)))
 print('exact cap',cap,'productMass cap',cap/120,'head',-sum(e[i]*ue[i][1]/16 for i in range(len(ue)) if kind[i]),'mixed',-sum(e[i]*ue[i][1]/7000 for i in range(len(ue)) if not kind[i]))
 print('eq terms',[(i,a) for i,a in enumerate(d) if a]);print('ue terms',[(i,a) for i,a in enumerate(e) if a])
