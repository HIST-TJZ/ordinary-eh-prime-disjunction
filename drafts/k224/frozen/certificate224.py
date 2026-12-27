from fractions import Fraction as F
from math import ceil
from local_linear_m3 import gate,broad_data,kl_excess
def dy(k):return F(2)**-k
def cap(m,N,s,c,H,lnH):return max(2*c*H,c*H+2*c*c*(1+F(7,10)*m-lnH))+4*H**3*N*s
# Exact independent normalized local linear coefficient certificate.
rows=gate()
chosen=next((x for x in rows if x[2]==[5,90,109815,3533368]),None)
assert chosen and chosen[0]>F(51,10000) and chosen[1]<384
# Actual parameters; fine EH stride recalculated from deck spare epsilon=1/1001.
K=224;n=2**K-3;f=F(1001,1000*n)
assert 1/((1-F(1,1001))*f)==n
assert n+2<2**K
A=F(27,2);b=dy(53);d=dy(55);t=dy(129);tau=t;rho=dy(17);Dgrid=2048;r=32;N=Dgrid+r;s=b+2*d
assert f<b/100 and f<tau/400 and f<rho/40000
assert 2*d<rho/400 and 50*s*r<1 and d< F(1,256)
assert 16*s<1 and 26*f<1
# h as actual signed cutoff and arithmetic room; H branches.
hf=3*f;hd=F(201,100)*b;hr=hd+2*d
Lr=F(37,10);v=F(16,100)
assert (2*Lr+v+1)*hf<26*f
assert (2*Lr+v+1)*hd<18*b
assert (2*Lr+v+1)*hr<16*s
assert F(136,10)<16
# Global base profile exact norm caps (even convolved/rescaled normalized).
eps=F(1,1024);norm=(1-eps**2)**3
for j,E,C in [(0,F(1024,3003),F(35,100)),(1,F(512,385),F(134,100)),(2,F(512,35),F(147,10)),(3,F(2304,7),F(332))]:
 assert E*(1+eps)**(2*j-1)/norm**2<C
assert F(9216,3125)*(1+eps)**2/norm**2<F(172,100)**2
assert F(134,100)*(F(502,100)+F(497,100))<A
assert 4*F(135,100)**2<8<A
# R316 compact support and direct boundary cutoff compatibility.
aa,bb,ss,e,delta,w=F(23,100),F(39,100),F(35,1000),F(1,100),F(75,1000),F(1,100)
H=1-aa+delta+w;B=ss+delta+w;As=bb+delta+w
assert H+B+3*e/2<1
assert 2*(As+e/8)+3*e<1-e-e/2
assert 2*As+3*F(1,100)+rho<1
assert 2*As+F(4,100)+3*rho<1
# Actual physical payment.
I0=3*N*N*A*s*s/b*cap(55,N,s,hr/s,16,F(27,10));I=384*I0
E=F(256,253)*640000*A*b*(2+53)
main=F(51,10000);window=d*(1-3*d)
target=(main-I-E)*window/2
assert target>0
CF=F(4297);C1=F(59671);P=(F(8,5)+F(5536,5)*b)*CF+16*b*C1
nlarge=max(55+1,129+4-55);mass=F(7,10)*(nlarge-1)+1;k=ceil(mass)+2
dl=min(d/2,t/(8*d));ds=tau/400
assert dl>=ds and dl>=dy(nlarge)
assert F(1000*k,1000*k-1)*mass/k<1
Ng=1024;Jg=(F(49,100)*Ng/F(501,1000)).numerator//(F(49,100)*Ng/F(501,1000)).denominator
Mg=Jg*Ng-Jg*(Jg+1)//2
jointprice=4*F(1001,1000)**2*F(Ng*Ng,Mg)/F(99,100)/F(9989,10000)**2
assert jointprice<F(17,2)
assert (1-F(201,100)*d)/2>F(49,100)
def logs(x):
 z=(x-1)/(x+1); lo=2*sum(z**(2*j+1)/F(2*j+1) for j in range(20));hi=lo+2*z**41/(41*(1-z*z))
 return lo,hi
assert logs(F(201,99))[1]<F(72,100)
assert logs(F(25,12))[0]>F(721,1000)
toll=F(25,12)*F(11,4)*k/F(999,1000)
c4=P*F(17,2)*toll/b+2
face=3*A*t/b/(1-2*d);tiny=70*d*t*t/b**3
m=(n-1).bit_length()
odd=A*f*(15*cap(m,6,f,F(3),26,F(3))+20*(9+4*26**3*6*f))/120
left=target-face-tiny
assert left>0 and 8*c4*odd<left**2
W=left/(2*odd);pay=face+tiny+2*c4/W+W*odd
assert pay<target
assert I+E+2*pay/window<main
# Opposite focus: old conservative 2D positive-degree bound is enough.
Nopp=2*Dgrid;S=F(1024);G=12;Dopp=2048
capold=max(F(1600),F(672)+F(112,5)*m)+160000*Nopp*200*f
Delta=9*Nopp*Nopp*Dopp*(Dopp+1+4*G)*A*f*capold
focus_sq=32**2*34/(d*rho)*Delta*S
fac=24*3/(Dgrid*ss*(1-(1-F(1,Dgrid)/ss)**3))
_,_,_,_,B_b,_,_=broad_data(ss,3)
ep1,ep2,*_=kl_excess(Dgrid-2,ss,delta,2*fac*B_b,w,False)
resid_sq=1700**2*(2/rho)*(1+F(7,10)*(17+1))*(ep1**2+F(3,10)*ep2**2)
assert fac**2<S
assert focus_sq<dy(14) and resid_sq<dy(14) # each <1/128; total <1/64 retained
print('K',K,'EH stride',n+2,'actual n label',n)
print('rear ratio',float((I+E)/main),'fee ratio',float(pay/target),'target',float(target))
print('local ratio',float((I+E+2*pay/window)/main))
print('I',float(I),'E',float(E),'face ratio',float(face/target),'tiny ratio',float(tiny/target))
print('odd ratio',float(W*odd/target),'fourth ratio',float(2*c4/W/target))
print('opposite focus²',float(focus_sq),'residual²',float(resid_sq),'broad KL',float(ep1),float(ep2))
print('W exact numerator',W.numerator,'denominator',W.denominator)
