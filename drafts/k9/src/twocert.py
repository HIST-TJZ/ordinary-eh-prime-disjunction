"""G191. Outward dyadic integration of the dimension-two starting
Selberg bound and a fixed number of alternating first-prime steps.
No differentiation at integer breaks, no infinite sieve iteration."""
from roughbound import *
def delay(H,R):
 assert H>=256 and 26<=R<=42 and R%2==0
 # step 1/m in x=s/2. g=2(x-1)/x^2. u'= -g(x) u(x-1)
 m=2*H; N=R*H
 L=[B]*(m+1);D=L.copy()
 G=[B*i*i//(2*m*m) for i in range(m+1)]
 d=[4,6,16,60,288];a=[1]
 from math import comb
 for k in range(5):a.append(sum(comb(k,j)*d[j]*a[k-j] for j in range(k+1)))
 assert a==[1,4,22,152,1256,12032]
 M=max(a[5],R//2*a[4]+4*a[3])
 assert M<=32768
 # Integrate cubic interpolant on first of 3 cells or on last (by reflection).
 err=div(M*B,4*m**5)
 def offsets(j):
  return (j,1) if j%m<=m-3 else (j+1,-1)
 def step(j,lo,hi):
  i,t=offsets(j)
  a=9*lo[i]+19*lo[i+t]-5*hi[i+2*t]+lo[i+3*t]
  b=9*hi[i]+19*hi[i+t]-5*lo[i+2*t]+hi[i+3*t]
  return a//(24*m)-err, div(b,24*m)+err
 for unit in range(1,R//2):
  lo=[0]*(unit*m);hi=lo.copy()
  for i in range(unit*m,(unit+1)*m+1):
   lo.append((2*m*(i-m)*L[i-m])//(i*i))
   hi.append(div(2*m*(i-m)*D[i-m],i*i))
  for j in range(unit*m,(unit+1)*m):
   a,b=step(j,lo,hi)
   L.append(max(0,L[-1]-b));D.append(min(D[-1],D[-1]-a))
   assert 0<=L[-1]<=D[-1]<=B
  for i in range(unit*m,(unit+1)*m+1):
   lo[i]=i*L[i]//m;hi[i]=div(i*D[i],m)
  for j in range(unit*m,(unit+1)*m):
   a,b=step(j,lo,hi)
   G.append(max(G[-1],G[-1]+a))
 assert len(G)==len(D)==len(L)==N+1
 assert F(3172,1000)<F(G[-1],B)<F(3173,1000)
 return G,dict(step=m,err=err,der=M,Dmax=max(v-u for u,v in zip(L,D)),Gend=G[-1],tag=fingerprint([L,D,G]))
@lru_cache(None)
def paired(H=2048,R=36,I=12):
 a,b=euler();cl=a*a//B;ch=div(b*b,B)
 n=R*H;ratio=F(3,8);M=2*1024**2
 assert M*ratio**R<F(1,2)
 # if s>=R, P <= M*rho^floor(s). Same for Q by explicit integration.
 assert 2*(R+1+ratio/(1-ratio))<(1-ratio)*ratio*R**2
 tail=Ce(2*H**2*M*ratio**R*((R+2)+ratio/(1-ratio))/(1-ratio))
 tilt=[Ce(M*ratio**i) for i in range(R+1)]
 G,dim=delay(H,R)
 P=[0]*H+[min(max(0,div(B*B,G[i])-cl),tilt[i//H]) for i in range(H,n+1)]
 def integrate(v):
  w=[0]*(n+1);w[n]=tail
  for i in range(n-1,H-1,-1):w[i]=w[i+1]+(2*i+2*H+1)*v[i]
  return w
 hist=[]
 for r in range(I):
  m=integrate(P)
  Q=[ch]*(2*H)+[min(ch,div(m[i-H],i*i)) for i in range(2*H,n+1)]
  v=integrate(Q)
  P=P[:2*H]+[min(P[i],div(v[i-H],i*i)) for i in range(2*H,n+1)]
  assert all(P[i]>=P[i+1]>=0 and Q[i]>=Q[i+1]>=0 for i in range(H,n))
  hist.append((r+1,P[5*H],Q[7*H],fingerprint([P,Q])))
 return cl,ch,P,Q,dict(H=H,R=R,I=I,B=B,cl=cl,ch=ch,tail=tail,hist=hist,delay=dim)
def lower(z,D=F(99,100),H=2048,R=36,I=12,panels=4096,extra=None):
 cl,ch,P,Q,info=paired(H,R,I)
 def where(t):
  x=(D-t)/z;assert 1<=x<R
  return (H*x).__floor__()
 x=where(0)
 L=F(cl-Q[x],B)/z**2
 val=[];d=(F(1,2)-z)/panels
 for i in range(panels):
  a=z+i*d;b=a+d
  w=1-2*a
  if extra:w=max(w,extra(a,b))
  val.append(Ce(w*d/a*F(ch+P[where(b)],B)/z**2))
 cost=F(sum(val),B);res=F(Fl(L-cost),B)
 data=dict(info,z=str(z),D=str(D),marks=fingerprint(val),panels=panels,L=str(L),cost=str(cost),low=str(res))
 print('PAIRED',float(z),float(L),float(cost),float(res),'P',float(F(P[where(F(1,2))],B)),'Q',float(F(Q[x],B)),flush=True)
 return res,data
if __name__=='__main__':
 for t in (11,12,13,14,15,16):
  res,data=lower(F(t,100))
  json.dump(data,(out/f'G191_joint{t}.json').open('w'),indent=1)
