"""Exact rational derivative energies and conservative H fourth reference."""
from fractions import Fraction as F
from math import factorial,isqrt,ceil
from functools import lru_cache
def su(x):
 x=F(x);D=2**128
 assert x>=0
 return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
@lru_cache(None)
def eneg(x):
 x=F(x);assert 0<=x<202
 p=F(1);s=p
 for n in range(1,201):p*=x/n;s+=p
 tail=p*x/201/(1-x/202)
 return 1/(s+tail),1/s
def epos(x):return 1/eneg(x)[0]
def padd(a,b):
 n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(n)]
def pscale(a,s):return [x*s for x in a]
def pder(a):return [i*a[i] for i in range(1,len(a))]
def pmul(a,b):
 c=[F(0)]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def exp_poly_int(p,q):
 # ∫0^1 p(u)e^-q u du = A−exp(-q)*B, exact interval
 A=F(0);B=F(0);s=F(1)
 for k,v in enumerate(p):
  if k:s+=q**k/factorial(k)
  a=v*factorial(k)/q**(k+1)
  A+=a;B+=a*s
 lo,hi=eneg(q)
 return A-B*(lo if B>=0 else hi)
def Hj(lam,a,b,j):
 # h_lambda=−(1−chi) exp(−lam*x), positive half-line exact pre-smooth upper
 lam=F(lam);l=b-a
 p=[F(0),F(0),F(0),F(10),F(-15),F(6)]
 for _ in range(j):p=padd(pscale(pder(p),1/l),pscale(p,-lam))
 I=exp_poly_int(pmul(p,p),2*lam*l)
 assert I>=0
 return eneg(2*lam*a)[1]*l*I+lam**(2*j)*eneg(2*lam*b)[1]/(2*lam)
def bounds(lam,a,b=F(99,100),eps=F(1,1000)):
 lam=F(lam);assert 0<a-eps<b+eps<1
 # mollifier shifts s∈[-eps,eps]: component derivative norms scale exp(lam*eps)
 H=[]
 for j in range(4):
  h=2*epos(lam*eps)*su(Hj(lam,a,b,j))+epos(2*lam*eps)*su(Hj(2*lam,a,b,j))
  H.append(h*h)
 E1=(su(lam/3)+su(H[1]))**2
 E2=(su(F(2,3)*lam**3)+su(H[2]))**2
 S=2*(H[0]+3*H[1]+3*H[2]+H[3])
 CH=F(11,4)**5*(S/3)**2
 CH1=F(11,4)**5*(S*F(10,6))**2
 # conservative R_H4 <= c0/b + c1
 c0=8*F(12,5)*CH+8*81*2412*lam*eneg(4*lam)[1]
 c1=8*(F(5664,5)*CH+16*CH1)
 return E1,E2,CH,CH1,c0,c1,H
if __name__=='__main__':
 from math import log2
 best={}
 for m in range(12,31):
  z=min(((bounds(m,F(a,100)),a) for a in range(60,93)),key=lambda x:x[0][4])
  (E1,E2,C,C1,c0,c1,H),a=z
  print(m,a,'A',ceil(10*E1),'E2',float(E2),'log2 c0',log2(float(c0)),'log2 c1',log2(float(c1)),'H3',float(H[3]),flush=True)
