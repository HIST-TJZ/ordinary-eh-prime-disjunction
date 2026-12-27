from math import ceil
import sys
sys.path.insert(0,'.')
from spline_marked_scan import *
from spline_exact_energy import pieces
from bernstein_exact_sums import bound_sums,evalpoly,dyup
from fractions import Fraction as F
def lnup(x):
 assert x>=1;k=0
 while x>=2:x/=2;k+=1
 def at(y):
  t=(y-1)/(y+1)
  return 2*sum(t**(2*j+1)/(2*j+1) for j in range(12))+2*t**25/(25*(1-t*t))
 return k*at(F(2))+at(x)
def h(k,N):
 if k==0:return F(0)
 return F(k)*(F(k,2)+F(3,2)+F(10,3)*lnup(F(N*k.bit_length(),k)))
def calc(g,D,L,R):
 p=proj(g);pg=pieces(p);hh=[(a,b,derivative(f)) for a,b,f in p];ph=pieces(hh)
 _,_,ER=bound_sums(pg,D);U=F(2**L,D**2)*energy(g,True)/2
 k=0;HH=F(0)
 for i in range(2,D):
  t=F(i,D)
  while t>ph[k][1]:k+=1
  v=evalpoly(ph[k][2],t);assert v>=0
  HH+=dyup(v*D*(1-t)**2/F(4*i*(i-1)))
 t=F(1,D);v=next(evalpoly(cs,t) for a,b,cs in ph if a<=t<=b)
 HU=F(2**L,4)*v*(1-t)**2
 H=[h(k,D+R) for k in range(R)]
 for tag,u,v in [('V',ER,2*ER+HH),('U',U,2*U+HU)]:
  best=min((max(H[:T+1])*u+max(H[k]*F(1,2**k) for k in range(T+1,R))*v,T) for T in range(1,R-1))
  x=best[0]/u
  print(D,L,R,tag,'ratio',float(x),'ceil',ceil(x),'T',best[1],flush=True)
D=2048;L=17;R=32;a,b,s=F(23,100),F(39,100),F(35,1000);m=2
calc(spline(a,b),D,L,R)
g=[(F(0),s,[F(-1)*comb(m-1,j)*(-1/s)**j for j in range(m)]),(s,F(1),[F(0)])]
calc(g,D,L,R)
