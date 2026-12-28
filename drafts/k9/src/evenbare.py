"""G207. Bare q=p_even identity. Integer factorial normalized recurrence,
no gauge coefficients, no signed correction, no floating point inputs."""
from fractions import Fraction as F
from math import comb,factorial
from functools import lru_cache
from pathlib import Path
import sys,os,json,hashlib
sys.set_int_max_str_digits(0)
out=Path(os.environ['KROOT'])/'results'
C=F(1001,1000);R=F(9,4);cap=F(27,10)
def up(x,n=152):return F((x*2**n).__ceil__(),2**n)
def down(x,n=152):return F((x*2**n).__floor__(),2**n)
def fmt(x):
 if isinstance(x,F):return str(x)
 if isinstance(x,dict):return {str(k):fmt(v) for k,v in x.items()}
 if isinstance(x,(list,tuple)):return list(map(fmt,x))
 return x
def dump(tag,x):
 p=out/(tag+'.json');p.write_text(json.dumps(fmt(x),indent=1)+'\n')
 return hashlib.sha256(p.read_bytes()).hexdigest()
def V(a):return 4*a if a else 1
@lru_cache(None)
def W(a):
 assert a>=1
 t=2*a+2
 w=F(2*V(t-1),t*t*(t-1))/R+sum(F(comb(t,l)*V(l-1)*V(t-l-1),t*(t-1)) for l in range(1,t))
 return max(1,w.__ceil__())
@lru_cache(None)
def rr(j,i,p):
 # R and Rsharp multiplied by (2j)!.  b on the new slot lies in [1,a].
 if not 1<=p<=i<=j:return (0,0)
 if p==1:return i,i*W(j)
 u=w=0
 for a in range(1,j-p+2):
  c=comb(2*j,2*a)
  for b in range(max(1,i-j+a),min(a,i-p+1)+1):
   v,t=rr(j-a,i-b,p-1)
   u+=c*v;w+=c*(t+v*W(a))
 return u,w
def cube(j,i,p):
 # [u^i]d taken three times. Triple product exceeds physical degree.
 u,w=rr(j,i,p)
 for a in range(i,j-i+1):
  c=comb(2*j,2*a)
  for q in range(1,p):
   v,r=rr(a,i,q);b,t=rr(j-a,i,p-q)
   u+=c*v*b;w+=c*(v*t+r*b)
 return 3*u,3*w
def one(N,I,h,Cb,tri=False,trace=False):
 assert N%2==I%2==0 and 0<I<N and (N+1)*h*R<1
 i=I//2
 s=b=F(0);rows=[]
 for j in range(i,N//2):
  m=N-2*j;t=Cb*comb(N-1,2*j)*h**(2*j)
  for p in range(1,min(j,m//2, (2 if tri else 1)*i)+1):
   l=m-2*p
   a,w=(cube if tri else rr)(j,i,p)
   if not a:continue
   assert w>=a
   pr=min(F(1),comb(m-1,l)*(5*h)**l)
   hd=(F(1003,1000)+F(2503,1000)*h*(m-1)/(l-1)) if l>=2 else 0
   s+=t*a*hd;b+=t*cap*w*pr
   if trace:rows.append((j,p,l,a,w,pr,hd))
 return s+b,dict(N=N,I=I,h=h,Cb=Cb,tri=tri,good=s,bad=b,fee=s+b,rows=rows)
def pair(N,I,h,Cb,trace=False):
 a,x=one(N,I,h,Cb,False,trace);b,y=one(N,N-I,h,Cb,False,trace)
 return a+b,dict(N=N,I=I,h=h,Cb=Cb,fee=a+b,near=x,far=y)
def odd(k,z,h,Cb,tr,trace=False):
 N=3*k
 v,p=one(N,k,h,Cb,True,trace)
 den=6*F(factorial(N-1),factorial(k-1)**3)*(z*z*(1-2*z))**k
 return v*tr/den,dict(k=k,z=z,tr=tr,den=den,cube=p,fee=v*tr/den)
def geo(t,K=10,ell=13):
 f=C/(2**K-3);b=f/ell;D=f*t;h0=f+2*b;Cb=C/b
 return f,b,D,h0,h0+D,Cb
def front(N,I,L,h0,Cb,D,trace=False):
 q,p=pair(N,I,h0,Cb,trace)
 a,t=pair(2*L,L,2*h0,Cb,trace)
 c=F(factorial(N-1),factorial(I-1)*factorial(N-I-1))
 W=(1-2*D)*c*sum(F((-1)**j*comb(N-I-1,j),I+j)*D**(I+j)*(1-F(1,2**(I+j))) for j in range(N-I))
 req=(a+q)/W;tr=F(101,100)*c*D**I/W
 return req,dict(N=N,I=I,L=L,h0=h0,Cb=Cb,D=D,W=W,c=c,req=req,tr=tr,main=p,floor=t)
if __name__=='__main__':
 for K in (10,9):
  f,b,D,h0,h,Cb=geo(12,K)
  z=F(137,1000)
  for k in (8,10,12,14,16,18):
   v,t=odd(k,z,h0,Cb,32)
   print('ODD',K,k,float(v),flush=True)
  for t in (10,12,13,14) if K==10 else (8,9,10):
   f,b,D,h0,h,Cb=geo(t,K)
   for i in (12,14,16):
    r,s=front(52,i,24,h0,Cb,D)
    print('FR',K,t,i,float(r),float(s['floor']['fee']/s['W']),float(s['tr']),flush=True)
   for n,i in [(20,8),(24,8),(26,8)] if K==10 else [(16,6),(18,8),(20,8)]:
    if R*h*(n+1)<1:
     r,s=pair(n,i,h,Cb)
     print('REV',K,t,n,i,float(r),float(s['near']['good']),float(s['near']['bad']),flush=True)

