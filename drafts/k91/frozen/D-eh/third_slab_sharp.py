"""Structural third-order slab bill, no K optimizer."""
from fractions import Fraction as F
def dy(k):return F(1,2**k)
def clog(x):
 n=x.numerator.bit_length()-x.denominator.bit_length()
 return n if F(2)**n>=x else n+1
def cap3(N):
 G=clog(F(N));n=N-7;c=F(1,3)+F(14,5)*G
 def phi(r,m1,m2):return r*r+3*r+2+(2*r+3)*m1+m2+c*(r+1+m1)
 mA=F(5,3);mB=F(29,20)+(sum(F(1,j) for j in range(2,n+2)) if n<1000 else F(7,10)*clog(F(n+1)))
 return 2*N**3*(phi(2,mA,(mA+1)**2)+phi(1,mB,(mB+1)**2))
def slab(d,t,delta,details=False):
 u=t/(4*d);assert u<=F(1,16)
 m=F(1547,3*5040)*delta
 low=F(0);best=None;parts=[]
 while u<F(1,16):
  w=2*(d+u);assert w<=F(1,6)
  # regular aggregated from this threshold (z≥1/3)
  reg=m/(d*u*(1-2*d-u))**2
  z=(low+reg,u,low,reg)
  if best is None or z<best:best=z
  # choose n from 1..5 optimal exponential clamp
  cand=[]
  for c in (1,2,3,4,5):
   n=int(F(c)/w);N=n+7;assert n>=2
   den=F(1,4)
   for i in range(1,7):den*=n+i
   lower=F(5,6)**(6*c)
   cand.append(cap3(N)*delta/(den*lower))
  bill=2*min(cand)/(d*u)**2
  low+=bill;parts.append((u,bill))
  u*=2
 reg=m/(d*F(1,16)*(1-2*d-F(1,16)))**2
 z=(low+reg,F(1,16),low,reg)
 if z<best:best=z
 return (best,parts) if details else best
if __name__=='__main__':
 # fixed representative widths, target not a certificate.
 d,t=dy(50),dy(115);K=100;f=F(1001,1000*(2**K-3));delta=512*(K+1)*42100*f*f
 z,parts=slab(d,t,delta,True)
 print('representative K100 d=2^-50,t=2^-115,delta/f²',float(delta/f**2))
 print('third low',float(z[0]),'cut',float(z[1]),'local',float(z[2]),'regular',float(z[3]))
 print('relative d',float(z[0]/d),'relative .001d',float(z[0]/(d/1000)))
 print('top parts',[(float(u),float(v/d)) for u,v in sorted(parts,key=lambda e:e[1],reverse=True)[:8]])
