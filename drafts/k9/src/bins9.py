"""G219. Direct 1024-bin switch. Exact masses from a single integer
primitive, no interior evaluation of the continuous bound."""
from fractions import Fraction as F
from math import lcm,comb
from pathlib import Path
import os,json
base=Path(os.environ['KROOT'])/'results'
def read(k):return json.loads((base/('G217_'+k+'.json')).read_text())
g=read('front');r=read('pair')
f=F(1001,509000);h=f*F(5,4);D=10*f;v=F(3,2)/(30*31*h*h)
bins=1024;den=(D/(2*bins)).denominator;unit=(D/(2*bins)).numerator
# U(x) = c x^9 (1-x)^19 [1 + gamma x^2].
C=10*comb(29,10)
gamma=v*12*comb(31,12)/C
u=[F(0)]*32
for j in range(20):
 for k,q in enumerate([1,-2,gamma,-2*gamma]):
  u[9+j+k]+=q*C*(-1)**j*comb(19,j)
P=[F(0)]+[x/(k*den**k) for k,x in enumerate(u,1)]
Q=lcm(*(x.denominator for x in P))
coef=[int(x*Q) for x in P]
def at(i):
 p=0
 for c in reversed(coef):p=p*unit*i+c
 return p
a=list(map(at,range(bins,2*bins+1)))
m=[y-x for x,y in zip(a,a[1:])]
assert min(m)>0 and sum(m)==a[-1]-a[0] and F(sum(m),Q)==F(g['W'])
raw=[h+F(unit*i,den) for i in range(bins+1,2*bins+1)]
t=lcm(*(v.denominator for v in raw));x=[int(v*t)for v in raw]
mom=[F(sum(b*y**k for b,y in zip(m,x)),sum(m)*t**k) for k in range(19)]
assert all(F(i)<=v<=F(j) for i,v,j in zip(g['E0'],mom,g['E'],strict=True))
v=sum(F(c)*b for c,b in zip(r['vec'],mom,strict=True))
assert F(r['smooth'])<=v<=F(r['priced'])
print('G219 direct 1024 actual bins and 19 moments PASS',float(v),'max slack',float(F(r['priced'])-v))
print('mass range',float(F(min(m),sum(m))),float(F(max(m),sum(m))))
