"""G216. Adjacent even activations at a common final head, exact version.
Use a diagonal scalar A(z)=sqrt(z)/sinh sqrt(z) only. Vectors (j,i,p)
index half nominal order, half activation and actual p2 slots.
No signed cancellation outside the good domain of the common diagonal."""
from evenbare import *
from collections import defaultdict
@lru_cache(None)
def hyp(j):return F(1,factorial(2*j+1))
@lru_cache(None)
def inv(j):return -sum(hyp(k)*inv(j-k) for k in range(1,j+1)) if j else F(1)
@lru_cache(None)
def zeta(j):
 assert j>0
 y=2*sum(k*hyp(k)*inv(j-k) for k in range(1,j+1))
 assert (-1)**(j+1)*y>0
 return abs(y)
def mono(j):return F(1,factorial(2*j))
def term(j):return F(W(j),factorial(2*j)) if j else F(1)
def add(*a):
 c=defaultdict(F)
 for b in a:
  for k,v in b.items():c[k]+=v
 return {k:v for k,v in c.items() if v}
def mul(a,b,d):
 c=defaultdict(F)
 for (j,i,p),u in a.items():
  for (k,t,q),v in b.items():
   if j+k+p+q<=d and i+t<=d//2:c[j+k,i+t,p+q]+=u*v
 return dict(c)
def der(a):return {k:v*k[1] for k,v in a.items() if k[1]}
def series(a,d):
 assert all(j>=1 and i>=0 for j,i,p in a)
 y={(0,0,0):F(1)}
 while a:
  y=add(y,mul(a,y,d));a=mul(a,a,d)
 return y
@lru_cache(None)
def grid(d=16):
 B={};U={};P={};Y={};A={};S={};J={(0,0,0):F(1)};Jw={}
 for j in range(1,d):
  if j<=d//2:A[j,j,0]=hyp(j);S[j,j,0]=zeta(j)/2
  J[j,0,1]=j*mono(j);Jw[j,0,1]=j*term(j)
  for i in range(1,min(j,d//2)+1):
   c=(j,i,1)
   B[c]=zeta(j) if j==i else sum(abs(inv(x))*mono(j-x) for x in range(i+1))
   U[c]=sum(abs(inv(x))*term(j-x) for x in range(i+1))
   P[c]=mono(j);Y[c]=term(j)
   assert U[c]>=B[c]>0 and Y[c]>=P[c]>0
 def times(a,b):return mul(a,b,d)
 V=series(B,d)
 M=times(der(B),V)
 Mw=times(add(der(U),times(U,M)),V)
 M=add(M,S)
 H=series(P,d);Hw=times(times(H,H),Y)
 X=add(der(A),times(A,M));Xw=times(A,Mw)
 Z=times(X,H);Zw=add(times(Xw,H),times(X,Hw))
 Q=times(J,Z);Qw=add(times(Jw,Z),times(J,Zw))
 return M,Mw,Q,Qw
def pay(N,I,h,Cb,trace=False,cut=5,d=16):
 assert 2<=I<=N//2 and N%2==I%2==0 and d>=N//2 and R*h*(N+1)<1
 c0=F(1003,1000);c1=F(2002*cut,1000*(cut-1))+F(1,2000)
 assert R<=cut and c1*(1-F(1,cut))>2*C
 M,MW,X,XW=grid(d)
 table=[];total=defaultdict(F);diag=[];charges=[]
 def line(j,p,a,w,key):
  m=N-2*j;l=m-2*p
  assert l>=0 and m>0 and (w>=a if p else w==0)
  v=Cb*F(factorial(N-1),factorial(m-1))*h**(2*j)
  hd=c0+c1*h*(m-1)/(l-1) if l else 0
  pr=comb(m-1,l)*(cut*h)**l if p else 0
  # Keep a positive polynomial without capping CDF by one, to integrate exactly in x.
  s=v*hd*a;u=v*w*cap*pr
  total[key]+=s;total[key+'bad']+=u
  if key=='D':diag.append((p,l,a,s))
  charges.append((2*j,F(v*a*c0/h**(2*j)) if l else F(0)))
  if l:charges.append((2*j+1,v*a*c1*(m-1)/(l-1)/h**(2*j)))
  if p:charges.append((2*j+l,v*w*cap*pr/h**(2*j+l)))
  if trace:table.append((key,j,p,l,a,w,s,u))
 for j in range(I//2,N//2):
  for p in range(min(I//2,N//2-j)+1):
   k=(j,I//2,p);a=M.get(k,0);w=MW.get(k,0)
   if a:line(j,p,a,w,'D' if 2*j==I else 'near')
  p=N//2-j;k=(j,I//2,p)
  if X.get(k):line(j,p,X[k],XW[k],'X')
 for j in range((N-I)//2,N//2):
  for p in range(1,min(N//2-j,(N-I)//2)+1):
   a,w=rr(j,(N-I)//2,p)
   if a:line(j,p,a*mono(j),w*mono(j),'far')
 vec=[F(0)]*(N+1)
 for k,x in charges:vec[k]+=x
 val=sum(total.values())
 assert val==sum(v*h**k for k,v in enumerate(vec)) and min(vec)>=0
 return val,dict(N=N,I=I,h=h,Cb=Cb,cut=cut,c0=c0,c1=c1,d=d,parts=dict(total),diag=diag,table=table,vec=vec,fee=val)
def match(N,I,h,Cb,tau,trace=False):
 assert N-I>=I+4 and 0<tau and tau*(I//2+1)<=F(49,5)
 d=(N+2)//2
 v=tau/(N*(N+1)*h*h)
 u,s=pay(N,I,h,Cb,trace,5,d);w,r=pay(N+2,I+2,h,Cb,trace,5,d)
 assert len(s['diag'])==I//2+1 and len(r['diag'])==I//2+2
 save=F(0);dx=[]
 for ((p,l,a,c),(q,m,b,z)) in zip(s['diag'],r['diag']):
  assert p==q and l==m and a>=tau*b and c>=v*z
  assert l>=2
  save+=2*v*z;dx.append((p,l,a,b,c,v*z))
 rate=u+v*w-save
 return rate,dict(N=N,I=I,tau=tau,v=v,first=s,second=r,grant=dx,save=save,fee=rate)
def beta(n,i):return F(i*comb(n-1,i))
def kernel(n,i):
 return [F(0)]*(i-1)+[beta(n,i)*(-1)**k*comb(n-i-1,k) for k in range(n-i)]
def conv(a,b):
 x=[F(0)]*(len(a)+len(b)-1)
 for i,v in enumerate(a):
  if v:
   for j,w in enumerate(b):x[i+j]+=v*w
 return x
def moment(a,D):
 return sum(v*D**i*(1-F(1,2**i))/i for i,v in enumerate(a,1))
def app(n,i,v,D,h,m=18):
 q=kernel(n,i)+[0,0];s=kernel(n+2,i+2)
 x=[a+v*b for a,b in zip(q,s,strict=True)]
 w=conv(x,[1,-2]);W=moment(w,D);z=w;E=[]
 for j in range(m+1):
  E.append(moment(z,D)/W);z=conv(z,[h,1])
 tr=F(101,100)*(beta(n,i)*D**i+v*beta(n+2,i+2)*D**(i+2))/W
 return W,E,tr,x
def run(t=F(10),ell=8,tau=F(49,30),N=30,I=10,fl=24,cut=4,trace=False):
 K=9;f,b,D,h0,h,Cb=geo(t,K,ell)
 u,q=match(N,I,h0,Cb,tau,trace)
 v=q['v']
 a,g=pair(2*fl,fl,2*h0,Cb,trace)
 W,E,tr,x=app(N,I,v,D,h0)
 floor=a*(1+v)
 B=(floor+u)/W
 raw,r=pay(18,6,h,Cb,trace,cut,9)
 e=sum(p*z for p,z in zip(E,r['vec'],strict=True))
 print('G216',t,ell,tau,N,I,'B',float(B),'e',float(e),'sum',float(B+e),'raw',float(raw),'tr',float(tr),'floor',float(floor/W),'save',float(q['save']/W),flush=True)
 return dict(K=K,t=t,ell=ell,tau=tau,N=N,I=I,fl=fl,cut=cut,front=q,lower=g,reverse=r,v=v,a=a,W=W,E=E,tr=tr,x=x,floor=floor,req=B,e=e)
if __name__=='__main__':
 for t,ell in ((F(10),8),(F(10),9),(F(19,2),9)):
  run(t,ell)

