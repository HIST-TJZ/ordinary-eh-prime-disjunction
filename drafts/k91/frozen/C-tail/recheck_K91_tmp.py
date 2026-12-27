"""Single representative R388 hybrid/third paper interface check. Not optimizer."""
from fractions import Fraction as F
from math import ceil,isqrt
from hybrid_taper_energy import bounds
from third_slab_sharp import slab as low
from third_slab_sharp_weighted import slab as weighted
def dy(k):return F(1,2**k)
def su(x):
 D=2**128;return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
def cap(m,N,s,c,H,lnH):return max(2*c*H,c*H+2*c*c*(1+F(7,10)*m-lnH))+4*H**3*N*s
K=91;b=dy(38);d=dy(39);t=dy(95);tau=dy(70)
f=F(1001,1000*(2**K-3));delta=513*(K+1)*42100*f*f
lam=20;a=F(84,100);E1,E2,CH,CH1,c0,c1,H=bounds(lam,a);A=ceil(10*E1)
Af=F(27,2);s=b+2*d;B=38;D=39
Bbar=F(46866789431,1099511627776);h_eff=49645;Ncap=135
I=3*h_eff*A*s*s/b*cap(D,Ncap,s,(F(201,100)*b+2*d)/s,16,F(27,10))
E=F(256,253)*640000*A*b*(2+B)
target=(Bbar-I-E)*d*(1-3*d)/2
# Check all main physical and localized transport parameter inequalities.
assert target>0 and f<=tau/400 and tau<=b and f<=d
dl=min(d/2,t/(8*d));ds=tau/400
assert ds<=dl and f<=ds
assert f<=dy(35)/100 and b<=dy(35) and 2*d<dy(35)
assert (1-F(201,100)*d)/2>F(49,100)
rho=F(3,3250);assert d<=rho/200 and 50*(b+2*d)*ceil(2/rho)<1
# Fine pure quartic retained rank margin: maximum grade n~5/[2(d+u)] +7 <=5/(2d)+7.
assert F(5,2*d)+7+3*(K+40)+4 < 1/(50*f)
# Third low and weighted high residual use actual f test.
L=low(d,t,delta)[0];J=weighted(d,t,delta)[0]
# upper harmonic Mertens: ceil(log2 1/d_large) = max(D+1,95+4-D)
nlarge=max(D+1,95+4-D);heat=ceil(F(7,10)*(nlarge-1)+1)+2
toll=F(25,12)*F(11,4)*heat/F(999,1000)
R=F(17,2)*toll*(c0/b+c1)+2*dy(80) # arbitrarily small fixed eventual slack
eps=F(1,2);err=(1+1/eps)*su(8*R*J)
face=3*A*t/b/(1-2*d);tiny=F(70,15)*E2*d*tau*tau/b**3
pay=(1+eps)*L+err+face+tiny
print('K',K,'Acoarse',A,'b,d,t,tau',B,D,95,70,'rear',float((I+E)/Bbar),'target/d',float(target/d))
print('branch ratios low,err,face,tiny',*[float(z/target) for z in ((1+eps)*L,err,face,tiny)],'total',float(pay/target))
# Opposite B R388 odd parity reference, C241 opened front partner (reserve4/rho).
lamR=65;M2=82346;M3=10965896
Dodd=3*Af*f*(cap(K,0,f,F(3),26,F(3))*M2+4*26**3*f*M3)
focus2=32**2*4/rho*F(lamR,4)*Dodd
print('opposite focus²',float(focus2),'strict inequalities',pay<target,focus2<dy(8))
