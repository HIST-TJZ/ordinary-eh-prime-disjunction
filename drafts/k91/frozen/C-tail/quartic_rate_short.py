from fractions import Fraction as F
from math import isqrt
L=F(101,100);a=F(1,200);v=F(1,1250);m=2;j=4
ell=L-1-a;H=1+F(j)*a/(m+1)
E1=F(j*j,2*j-1)+F(j*j)*a/(2*m+1)+F(6,5)*H*H/ell
E2=F(j*j*(j-1)**2,2*j-3)+F(j*j*m*m,a*(2*m-1))+12*H*H/ell**3
def su(x):
 x=F(x);D=2**40
 return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
A=F(134,100)*(su(F(246)*F(101,100)/v)+2*su(F(97300000)*F(101,100)*v))
print('E1',E1,float(E1),'E2',E2,float(E2),'A4',float(A),'room',float(3*(2*L+v+1)))
assert E1<F(246) and E2<97300000 and A<1510 and 3*(2*L+v+1)<F(92,10)
