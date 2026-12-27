from fractions import Fraction as F
from math import ceil
from poisson_stick_parity_r385 import ap
from poisson_stick_r384 import q,sig
from poisson_harmonic_exact_r377 import expminus_up,tail_power
import sys
sys.path.insert(0,'../C-tail')
from poisson_moments import mh,logup
S=2**72
def up(x):return ceil(F(x)*S)
def cd(a,b):return -(-a//b)
def exact_DP(J):
 # V[p][k][r] integer upper at fixed grade J, normalized B.
 V=[[None]*(J+1) for _ in [0,1]]
 for k in [2,3]:
  for p in [0,1]:V[p][k]=[0]*((J-k)//2+2)
 for k in range(4,J+1):
  R=(J-k)//2+1
  for p in [0,1]:
   ak=ap(k,p);vs=[0]*(R+1);V[p][k]=vs
   if not ak:continue
   data=[]
   for i in range(1,k):
    pi=q(i)*ap(k-i,1-p)/(k*ak);a=i-1;b=k-i-1
    t=F(1) if a==b==0 else F(3,2) if min(a,b)==0 else F(2)
    data.append((pi,t,sig(a,b),k-i))
   # exact affine cost envelopes, compute sorted prefix slopes to avoid O(k²)
   d0=sorted(data,key=lambda z:z[0]);sumT=sum(z[1] for z in data);sumS=sum(z[2] for z in data);A=sum(z[0]*z[1] for z in data);C=sum(z[0]*z[2] for z in data)
   cand=[(up(A),up(C))];prev=F(0);slopeA=1-sumT;slopeC=-1-sumS
   for pi,t,sg,_ in d0:
    A+=(pi-prev)*slopeA;C+=(pi-prev)*slopeC;prev=pi;cand.append((up(A),up(C)));slopeA+=2*t;slopeC+=2*sg
   actual=[(up(pi),kk) for pi,t,sg,kk in data if pi>0 and kk>=2]
   for r in range(1,R+1):
    cost=min(a*r+c for a,c in cand)
    future=sum(pi*V[1-p][kk][r+1] for pi,kk in actual)
    vs[r]=max(0,cost)+cd(future,S)
 return [[F(8)*ap(n,p)*F(2,3)*F(V[p][n][1],S) if n>=2 and ap(n,p)>0 else F(0) for n in range(J+1)] for p in [0,1]]
def exact(lam,J):
 he=exact_DP(J);mu=F(2*lam);em=expminus_up(mu);pj=F(1);A=[F(0),F(0)];B=[F(0),F(0)]
 for j in range(J):
  n=j+1
  for p in [0,1]:A[p]+=pj*n*n*he[p][n];B[p]+=pj*n*n*n*he[p][n]
  pj*=mu/F(j+1)
 a=logup(mu)-1;z=1/mu;coeff=[4*a*a+3*a+2,(8*a+3)*z,4*z*z]
 At=2*sum(co*tail_power(mu,J,2+i,pj) for i,co in enumerate(coeff));Bt=2*sum(co*tail_power(mu,J,3+i,pj) for i,co in enumerate(coeff))
 for pp in [0,1]:
  M2=ceil((A[pp]+At)*em);M3=ceil((B[pp]+Bt)*em);Ncap=ceil(F(M3,M2))+1
  print('EXACT',lam,pp,J,'M2',M2,'M3',M3,'Ncap',Ncap,'h130 weighted',float(he[pp][130]),'ratio',float(F(M2)/mh(F(lam))[0]),flush=True)
if __name__=='__main__':
 exact(65,230)
 exact(70,240)
