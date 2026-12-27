from fractions import Fraction as F
from math import comb,isqrt
from itertools import pairwise

def add(p,q):
 r=[F(0)]*max(len(p),len(q))
 for i,a in enumerate(p):r[i]+=a
 for i,a in enumerate(q):r[i]+=a
 return r
def scale(p,s):return [s*a for a in p]
def mul(p,q):
 r=[F(0)]*(len(p)+len(q)-1)
 for i,a in enumerate(p):
  for j,b in enumerate(q):r[i+j]+=a*b
 return r
def compose_aff(p,a,b):
 r=[F(0)]
 for i,c in enumerate(p):r=add(r,[c*comb(i,j)*a**j*b**(i-j) for j in range(i+1)])
 return r
def integral(p,a,b):
 return sum(c*(b**(i+1)-a**(i+1))/F(i+1) for i,c in enumerate(p))
def derivative(p):
 return [i*c for i,c in enumerate(p) if i]
def evalp(p,x):
 y=F(0)
 for c in reversed(p):y=y*x+c
 return y
def spline(a,b):
 d=b-a;v=F(1,2)-a
 A=[v,-d,2*d-3*v,2*v-d] # (1−u)^2(v+(2v−d)u)
 # check u1=0, A'(u1)=0
 assert evalp(A,F(1))==0 and evalp(derivative(A),F(1))==0
 g=scale(compose_aff(derivative(A),1/d,-a/d),1/d)
 return [(F(0),a,[F(-1)]),(a,b,g),(b,F(1),[F(0)])]
def proj(g):
 # g support before .5; positive mirror with sign−
 left=[(l,r,scale(p,F(1,2))) for l,r,p in g if r<=F(1,2)]
 last=left[-1][1]
 return left+[(last,1-last,[F(0)])]+[(1-r,1-l,scale(compose_aff(p,F(-1),F(1)),F(-1))) for l,r,p in reversed(left)]
def energy(seg,der=False):
 return sum(integral(mul(derivative(p) if der else p,derivative(p) if der else p),l,r) for l,r,p in seg)
def diffE(seg,t):
 cuts=sorted(set([F(0),1-t]+[x for l,r,p in seg for x in [l,r,l-t,r-t] if 0<x<1-t]))
 total=F(0)
 for a,b in pairwise(cuts):
  x=(a+b)/2;p=next(p for l,r,p in seg if l<=x<=r)
  q=next(p for l,r,p in seg if l<=x+t<=r)
  dif=add(compose_aff(q,F(1),t),scale(p,F(-1)))
  total+=integral(mul(dif,dif),a,b)
 assert total>=0
 return total
# For exact upper bound Jensen on each mesh interval gives markedEnergy<=sum D E(i/D)/i².
def marked(seg,D):
 out=0;scaleup=2**36
 for i in range(1,D):
  v=F(D,i*i)*diffE(seg,F(i,D))*scaleup
  out+=(v.numerator+v.denominator-1)//v.denominator
 return F(out,scaleup)
if __name__=='__main__':
 for a,b in [(F(7,25),F(19,50)),(F(1,4),F(2,5)),(F(3,10),F(19,50))]:
  g=spline(a,b);p=proj(g)
  print('A',a,b,'Eg',float(energy(g)),'Eh',float(energy(g,True)), 'project Eh',float(energy(p,True)),flush=True)
  # exact at D=2^14 actual target. 32k optional later.
  for d in [2**13,2**14]:
   E=marked(p,d);print('D',d,'marked_E',float(E),flush=True)
