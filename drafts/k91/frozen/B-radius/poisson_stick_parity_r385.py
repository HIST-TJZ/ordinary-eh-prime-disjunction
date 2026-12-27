from fractions import Fraction as F
from functools import lru_cache
from math import ceil
from poisson_stick_r384 import q,sig
from poisson_harmonic_exact_r377 import expminus_up,tail_power
import sys
sys.path.insert(0,'../C-tail')
from poisson_moments import mh,logup
@lru_cache(None)
def ap(n,p):
 # p=0 even, p=1 odd; positive composition sizes≥2
 if n==0:return F(1) if p==0 else F(0)
 if n==1:return F(0)
 return F(1,8)+((-1)**p)*F(1-n,2**(n+1))
def exact_parity(J):
 S=2**80;up=lambda x:F(ceil(x*S),S)
 al=[[F(0)]*(J+1) for _ in range(2)];be=[[F(0)]*(J+1) for _ in range(2)]
 for k in range(4,J+1):
  for p in [0,1]:
   ak=ap(k,p)
   if not ak:continue
   theta=1/(8*ak)
   A=F(1);C=F(-1)
   for i in range(1,k):
    d=abs(1-8*q(i)*ap(k-i,1-p))
    a=i-1;b=k-i-1;t=F(1) if a==b==0 else F(3,2) if min(a,b)==0 else F(2)
    A+=d*t;C+=d*sig(a,b)
   al[p][k]=up(theta/k*A+sum(q(i)*ap(k-i,1-p)/(k*ak)*al[1-p][k-i] for i in range(2,k-1) if ap(k-i,1-p)))
   be[p][k]=up(theta/k*C+sum(q(i)*ap(k-i,1-p)/(k*ak)*(al[1-p][k-i]+be[1-p][k-i]) for i in range(2,k-1) if ap(k-i,1-p)))
 h=[[max(F(0),F(2,3)*(a+b)) for a,b in zip(al[p],be[p])] for p in [0,1]]
 # h values conditional; normalize each weighted parity via 2*prob parity (reference λ/4)
 return [[F(8)*ap(n,p)*h[p][n] for n in range(J+1)] for p in [0,1]],h
def exact(lam,J):
 he,hc=exact_parity(J);mu=F(2*lam);em=expminus_up(mu);p=F(1);A=[F(0),F(0)];B=[F(0),F(0)]
 for j in range(J):
  n=j+1
  for pp in [0,1]:
   A[pp]+=p*n*n*he[pp][n];B[pp]+=p*n*n*n*he[pp][n]
  p*=mu/F(j+1)
 a=logup(mu)-1;z=1/mu;coeff=[4*a*a+3*a+2,(8*a+3)*z,4*z*z]
 # tail normalize factor2; old per-word mean h conservative for both subset
 At=2*sum(co*tail_power(mu,J,2+i,p) for i,co in enumerate(coeff));Bt=2*sum(co*tail_power(mu,J,3+i,p) for i,co in enumerate(coeff))
 out=[]
 for pp in [0,1]:
  M2=ceil((A[pp]+At)*em);M3=ceil((B[pp]+Bt)*em);Ncap=ceil(F(M3,M2))+1
  print('EXACT',lam,pp,'J',J,'M2',M2,'M3',M3,'Ncap',Ncap,'tail',float(At*em),'h130',float(hc[pp][130]),'ratio',float(F(M2)/mh(F(lam))[0]),flush=True);out.append((M2,M3,Ncap))
 return out
if __name__=='__main__':
 he,h=exact_parity(200)
 for n in [4,5,10,20,40,80,130,200]:print(n,*[float(h[p][n]) for p in [0,1]],flush=True)
 for lam,J in [(65,230),(70,240),(100,340)]:exact(lam,J)
