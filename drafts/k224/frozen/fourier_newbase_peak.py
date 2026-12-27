from fractions import Fraction as F
from math import isqrt
def A(t):
 # decreasing alternating terms from k>t/2; t<=32
 x=t*t;term=x/4;s=term
 for k in range(1,64):
  term*=(-x)*F(2*k,(2*k+2)*(2*k+2)*(2*k+1));s+=term
 k=64;nxt=term*(-x)*F(2*k,(2*k+2)*(2*k+2)*(2*k+1))
 return s,s+nxt
def ceilq(x,D):return F(-(-x.numerator*D//x.denominator),D)
def expup(x):
 assert x>=0
 if x>32:raise ValueError(x)
 x=x/32;term=F(1);s=term
 for i in range(1,18):term*=x/i;s+=term
 nxt=term*x/18
 return ceilq((s+nxt/(1-x/19))**32,2**40)
def sqrtup(x):
 D=2**20
 return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
N=32;T=16;grid=[]
for j in range(T*N):
 a,b=F(j,N),F(j+1,N)
 J=max(F(0),ceilq(8*A(b)[1]-2*A(2*b)[0],2**40))
 e=expup(J/2)
 grid.append((a,e,e*sqrtup(1+J)))
J=ceilq(8*A(F(T))[1]-2*A(F(2*T))[0]+F(18,T),2**40)
tail=expup(J/2)/T**3
best=None
for k in range(150,401,5):
 R=F(k,100)
 S=2*(R**6*F(35,100)+3*R**4*F(134,100)+3*R**2*F(147,10)+332)
 I=sum(ceilq(e/(R*R+a*a)**3/N,2**42) for a,e,e1 in grid)+tail/(2*T*T)
 # sqrt(1+J +6ln(t/T)) <= sqrt(1+J)+sqrt6*t/T
 I1=sum(ceilq(e1/(R*R+a*a)**3/N,2**42) for a,e,e1 in grid)+tail/(T*T)*(sqrtup(1+J)/2+sqrtup(F(6)))
 C=(S*I/3)**2
 C1=(S*I1/3)**2
 P=50*((1+F(7,10)*75)*C+F(1001,1000)*C1)
 cand=P,R,C,C1,I,I1
 if best is None or cand<best:best=cand
print('R',best[1],'C',float(best[2]),'C1',float(best[3]),'P',float(best[0]),'I',float(best[4]),'I1',float(best[5]))
print('C ceil',-(-best[2].numerator//best[2].denominator),'C1 ceil',-(-best[3].numerator//best[3].denominator))
