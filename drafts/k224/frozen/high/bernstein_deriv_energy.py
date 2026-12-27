from fractions import Fraction as F
from math import comb,factorial,ceil,floor
from functools import lru_cache
from pathlib import Path
D=2**11
a,b,s=F(23,100),F(39,100),F(35,1000)
def A(x):
 if x<=a:return F(1,2)-x
 if x>=b:return F(0)
 u=(x-a)/(b-a);v=F(1,2)-a;p=2*v-(b-a)
 return (1-u)**2*(v+p*u)
def H(x):return (A(x)+F(1,2)-x+A(1-x))/2
def B(x):return F(14,100)*max(F(0),1-x/s)**3
@lru_cache(None)
def C(n,k):return comb(n,k)
def valdiff(f,j,k):
 return sum((-1)**(j-i)*comb(j,i)*f(F(k+i,D)) for i in range(j+1))
def coeff(f,j,k):
 return F(__import__("math").prod(D-i for i in range(j)))*valdiff(f,j,k)
def supp(knots,j):
 return sorted({i for x in knots for i in range(max(0,floor(x*D)-j),min(D-j+1,ceil(x*D)+1))})
def energy_sparse(f,j,knots):
 n=D-j; cs=[(k,coeff(f,j,k)) for k in supp(knots,j)];cs=[(k,z) for k,z in cs if z]
 p=F(0)
 for i,(k,x) in enumerate(cs):
  for l,y in cs[i:]:
   vv=F(C(n,k)*C(n,l),(2*n+1)*C(2*n,k+l))
   p+= (1 if k==l else 2)*x*y*vv
 assert p>=0
 return p,len(cs)
def energy_jensen(f,j):
 n=D-j
 # avoid D! each loop
 c=F(1)
 for i in range(j):c*=D-i
 return sum((c*valdiff(f,j,k))**2 for k in range(n+1))/(n+1)
if __name__=='__main__':
 for j in range(3,12):
  eb,_=energy_sparse(B,j,[s])
  es=energy_jensen(H,j) if j==3 else energy_sparse(H,j,[a,b,1-b,1-a])[0]
  print(j,float(eb),float(es), 'log2 ceil', ceil(__import__('math').log2(float(eb))),ceil(__import__('math').log2(float(es))),flush=True)
  # Save compact exact dyadic ceilings sufficient for tilt theorem.
  with open(Path(__file__).with_name('bernstein_deriv_energy_bounds.txt'),'a' if j>3 else 'w')as g:
   g.write(str(j)+' '+str(ceil(__import__('math').log2(float(eb))))+' '+str(ceil(__import__('math').log2(float(es))))+'\n')
  assert eb<=2**ceil(__import__('math').log2(float(eb))) and es<=2**ceil(__import__('math').log2(float(es)))
