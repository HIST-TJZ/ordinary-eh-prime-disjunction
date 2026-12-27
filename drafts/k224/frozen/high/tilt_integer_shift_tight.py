from bernstein_deriv_energy import *
from math import sqrt,isqrt,log2
def weighted_sparse(f,j,knots):
 n=D-j;cs=[(k,coeff(f,j,k)) for k in supp(knots,j)];cs=[(k,z) for k,z in cs if z]
 p=F(0)
 for i,(k,x) in enumerate(cs):
  for l,y in cs[i:]:
   vv=F(C(n,k)*C(n,l),(2*n+2*j-3)*C(2*n+2*j-4,k+l+j-2))
   p+=(1 if k==l else 2)*x*y*vv
 assert p>=0
 return p
def weighted_jensen(f,j):
 n=D-j
 # beta ratio via factorial products at j−1: binom(n,k)/binom(n+2j−2,k+j−1)
 den=__import__('math').prod(n+i for i in range(1,2*j-3))*(n+2*j-3)
 val=F(0)
 for k in range(n+1):
  num=__import__('math').prod(k+i for i in range(1,j-1))*__import__('math').prod(n-k+i for i in range(1,j-1))
  val+=coeff(f,j,k)**2*F(num,den)
 return val
def dyup(x):
 n=ceil(log2(float(x)));unit=F(2)**(n-16)
 y=ceil(x/unit)*unit
 assert y>=x
 return y
def sq_up(x):
 den=2**120;return F(isqrt(ceil(x*den**2))+1,den)
# j1 raw via earlier actual energy ceilings
B_E=[F(126,125)]
delta=b-a;v=F(1,2)-a
P=[-delta,4*delta-6*v,6*v-3*delta]
EA1=a+sum(P[i]*P[j]/F(i+j+1)/delta for i in range(3) for j in range(3))
S_E=[(1+2*EA1)/4]
for j in range(2,13):
 be=weighted_jensen(B,j) if j<=3 else weighted_sparse(B,j,[s])
 se=weighted_jensen(H,j) if j<=3 else weighted_sparse(H,j,[a,b,1-b,1-a])
 B_E.append(dyup(be));S_E.append(dyup(se))
 print('energy',j,str(B_E[-1]),str(S_E[-1]),flush=True)
B_E=[q*F(1015,1000)**2 for q in B_E]
def T(a,E):
 return sum(F(comb(a,j),factorial(j-1)**2)*E[j-1] for j in range(1,a+1))
