"""G176. Rational double rough bound from a finite elementary sieve.
Base weights: Selberg square, with the short G or its tilted tail.
Alternating Buchstab at most 2I times. The tabulated U,L are envelopes
of finite actual one-variable weights, not assertions of independence.
All widths normalized relative to log X. See accompanying report."""
from fractions import Fraction as F
from functools import lru_cache
import json,hashlib,os
from pathlib import Path
out=Path(os.environ['KROOT'])/'results'
B=2**60
def Ce(x):return (x*B).__ceil__()
def Fl(x):return (x*B).__floor__()
def div(x,y):return (x+y-1)//y
def fingerprint(r):return hashlib.sha256(json.dumps(r,separators=(',',':')).encode()).hexdigest()
def expbounds(x,N=90):
 assert 0<=x<N-1
 z=t=F(1)
 for i in range(1,N+1):t*=x/i;z+=t
 return z,z+t*x/(N+1-x)
def euler():
 n=100000
 D=2**45
 a=sum(D//i for i in range(1,n+1))
 # H_n-log(n+1) <= gamma <= H_n -log n.
 x=n/expbounds(F(a+n,D))[1]
 y=(n+1)/expbounds(F(a,D))[0]
 assert F(56145,100000)<x<y<F(56147,100000)
 # exp((exp(2)-1)*1.02)<1024. 1/e < 3/8.
 assert expbounds(F(2))[1]<F(37,5) and expbounds(F(33,5))[1]<1024 and F(8,3)<expbounds(F(1))[0]
 return Fl(x),Ce(y)
@lru_cache(None)
def grid(H=1024,R=24,I=12):
 assert R>=20 and H>=64 and I>=1
 # V denotes the asymptotic small-prime reference on one column.
 # In units of (log X)/D_X times the actual width, V tends to c=e^-gamma.
 cl,ch=euler()
 n=H*R
 ratio=F(3,8)
 # For s>=R both errors <=2048*(3/8)^floor(s).
 # lower error inherits the same envelope by integrating the upper.
 assert 1024*ratio**R<F(1,2) and 1/(ratio*(1-ratio)*R)<1
 tail=Ce(2048*ratio**R/(1-ratio))
 tilt=[Ce(2048*ratio**i) for i in range(R+1)]
 P=[0]*H+[min(max(B,div(2*B*H,i))-cl,tilt[i//H]) for i in range(H,n+1)]
 def integrate(v):
  w=[0]*(n+1)
  w[n]=H*tail
  for i in range(n-1,H-1,-1):w[i]=w[i+1]+v[i]
  return w
 info=[]
 for r in range(I):
  m=integrate(P)
  Q=[ch]*(2*H)+[min(ch,div(m[i-H],i)) for i in range(2*H,n+1)]
  b=integrate(Q)
  E=div(b[2*H],3*H)
  T=[0]*H+[div(3*H*E+(3*H-i)*ch,i) for i in range(H,3*H)]
  T.extend(div(b[i-H],i) for i in range(3*H,n+1))
  P=[min(x,y) for x,y in zip(P,T)]
  assert min(P)>=0 and min(Q)>=0
  assert all(P[i]>=P[i+1] and Q[i]>=Q[i+1] for i in range(H,n))
  info.append((r+1,P[3*H],Q[4*H],fingerprint([P,Q])))
 return cl,ch,P,Q,dict(H=H,R=R,I=I,B=B,cl=cl,ch=ch,tail=tail,hist=info)
def rough(z=F(21,200),D=F(199,200),H=1024,R=24,I=12,panels=4096):
 cl,ch,P,Q,info=grid(H,R,I)
 def where(t):
  u=(D-t)/(2*z);assert 1<=u<R
  return (H*u).__floor__()
 def upper(t):return ch+P[where(t)]
 U=upper(0);L=cl-Q[where(0)]
 assert 0<L<=U
 before=F(U*(2*L-U),B**2)/z**2
 pieces=[];d=(F(1,2)-z)/panels
 for i in range(panels):
  a=z+i*d;b=a+d
  pieces.append(Ce(d*(1-2*a)/a*F(upper(b)**2,B**2)/z**2))
 cost=F(sum(pieces),B)
 low=F(Fl(before-cost),B)
 info.update(dict(z=str(z),D=str(D),U=U,L=L,before=str(before),cost=str(cost),low=str(low),panels=panels,marks=fingerprint(pieces)))
 print('VECT',str(z),str(D),'U,L',float(F(U,B)),float(F(L,B)),'start',float(before),'marks',float(cost),'lower',float(low),'slack',str(before-cost-low),flush=True)
 return low,info
if __name__=='__main__':
 low,p=rough()
 assert low>F(18,5)
 json.dump(p,(out/'G176_sieve.json').open('w'),indent=1)

