"""G014 exact arithmetic for normalized complementary profiles.
phi'=j on the left endpoint of a linear decay interval, then 0.
A constant terminal value cancels against Q on nonempty lists.
A smooth splice inside 1/(100*j) is justified separately by H2 convergence.
"""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import os,json
def up(x,n=40):
 m=1<<n;i=isqrt(x.numerator*m*m//x.denominator)
 if i*i*x.denominator!=x.numerator*m*m:i+=1
 assert F(i,m)**2>=x
 return F(i,m)
def one(j,a=None,u=None,ratio=F(5)):
 assert 2<=j
 if a is None:a=min(F(2,25),F(1,j))
 if u is None:u=F(3,8*j)
 E1=F(j*j,2*j-1)+F(j*j)*a/3
 E2=F(j*j*(j-1)**2,2*j-3)+F(j*j)/a
 # allow strictly positive smoothing tolerance
 e1=E1*F(1001,1000);e2=E2*F(1001,1000)
 L=1+a+min(F(1,100),a/100)
 assert u<L and 2*L+u<4
 g=up(e1/u)+2*up(u*e2)
 return L,u,e1,e2,ratio*g
def run():
 rows={}
 for j in range(2,151):
  L,u,e1,e2,g=one(j)
  assert L<F(11,10) and g<6400
  assert g<max(F(114),16*j)
  rows[str(j)]=[str(x) for x in (L,u,e1,e2,g)]
 for j in range(2,301):
  L,u,e1,e2,g=one(j,F(1,j))
  assert g<16*j
  assert L**(j-1)<3
 print('PASS fixed j=2..150 upper',float(max(F(a[-1]) for a in rows.values())))
 print('PASS adaptive j=2..300 G<16j L^(j−1)<3')
 json.dump(dict(standard=rows),(Path(os.environ['KROOT'])/'results/G014_pure.json').open('w'),indent=1)
if __name__=='__main__':run()
