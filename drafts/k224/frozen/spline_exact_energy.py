from fractions import Fraction as F
from math import comb
import sympy as sy
from spline_marked_scan import spline,proj,energy,compose_aff,derivative
x,t=sy.symbols('x t')
def rat(z):return sy.Rational(z.numerator,z.denominator)
def poly(p,x):return sum(rat(c)*x**i for i,c in enumerate(p))
def linear(v):return rat(v[0])+v[1]*t
def frac(z):return F(int(z.p),int(z.q))
def log_unit(u,N=40):
 r=(u-1)/(u+1); val=2*sum(r**(2*j+1)/F(2*j+1) for j in range(N))
 rem=2*r**(2*N+1)/F(2*N+1)/(1-r*r)
 return val,val+rem
L2,U2=log_unit(F(2))
def log_interval(u):
 k=0
 while u<1:u*=2;k-=1
 while u>2:u/=2;k+=1
 a,b=log_unit(u)
 return (a+k*L2,b+k*U2) if k>=0 else (a+k*U2,b+k*L2)
def pieces(seg):
 knots=sorted(set(l for l,r,p in seg)|{seg[-1][1]})
 ts=sorted({b-a for a in knots for b in knots if b>a}|{F(0),F(1)})
 out=[]
 for lo,hi in zip(ts,ts[1:]):
  mid=(lo+hi)/2
  cuts=[(F(0),0),(F(1),-1)]+[(k,0) for k in knots]+[(k,-1) for k in knots]
  cuts=sorted(set(v for v in cuts if 0<=v[0]+v[1]*mid<=1-mid),key=lambda z:z[0]+z[1]*mid)
  total=0
  for a,b in zip(cuts,cuts[1:]):
   xm=(a[0]+a[1]*mid+b[0]+b[1]*mid)/2
   if a[0]+a[1]*mid==b[0]+b[1]*mid:continue
   left=next(p for l,r,p in seg if l<=xm<=r)
   right=next(p for l,r,p in seg if l<=xm+mid<=r)
   d=sy.expand(poly(right,x+t)-poly(left,x))
   prim=sy.integrate(sy.expand(d*d),x)
   total+=prim.subs(x,linear(b))-prim.subs(x,linear(a))
  total=sy.Poly(sy.expand(total),t)
  out.append((lo,hi,[(int(e[0]),frac(c)) for e,c in total.terms()]))
 return out
def integ(pieces,k):
 lo=up=F(0)
 for a,b,coeffs in pieces:
  for n,c in coeffs:
   j=n-k
   if j==-1:
    assert a>0 or c==0
    l,h=log_interval(b/a)
    if c<0:l,h=h,l
    lo+=c*l;up+=c*h
   else:
    assert a>0 or j+1>0 or c==0
    v=c*(b**(j+1)-a**(j+1))/(j+1)
    lo+=v;up+=v
 return lo,up
def bv(seg):
 # h=g', piecewise linear. TV with zero extension.
 vals=[];B=F(0);tv=F(0)
 from spline_marked_scan import evalp
 prev=F(0)
 for l,r,p in seg:
  h=derivative(p);a=evalp(h,l);b=evalp(h,r)
  B=max(B,abs(a),abs(b));tv+=abs(a-prev)+abs(b-a);prev=b
 tv+=abs(prev)
 return B,tv
if __name__=='__main__':
 for a,b in [(F(7,25),F(19,50)),(F(1,4),F(2,5)),(F(13,50),F(39,100)),(F(27,100),F(39,100)),(F(27,100),F(2,5))]:
  g=spline(a,b);p=proj(g);pp=pieces(p); W=integ(pp,1)[1]+F(1,4);E=integ(pp,2)[1]; B,TV=bv(p)
  print('A',a,b,'Eg',float(energy(g)),'Eh',float(energy(g,True)),'W0',float(W),'E0',float(E),'B,TV',float(B),float(TV),'RiemannLip',float(B*B+B*TV),flush=True)
