from fractions import Fraction as F
from functools import lru_cache
from spline_exact_energy import pieces

def evalpoly(cs,t):
 # list (exponent, coeff), Horner dense
 n=max((j for j,c in cs),default=0);a=[F(0)]*(n+1)
 for j,c in cs:a[j]=c
 x=F(0)
 for c in reversed(a):x=x*t+c
 return x

def dyup(x,bits=48):
 y=x*2**bits
 return F((y.numerator+y.denominator-1)//y.denominator,2**bits)

def bound_sums(pieces,D):
 k=0;W=E=ER=F(0)
 for i in range(1,D):
  t=F(i,D)
  while t>pieces[k][1]:k+=1
  v=evalpoly(pieces[k][2],t)
  assert v>=0,(i,v)
  W+=dyup(v/i);E+=dyup(v*D/i**2)
  if i>=2:ER+=dyup(v*D/(i*(i-1)))
 return W,E,ER
