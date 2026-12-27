from fractions import Fraction as F
from math import comb,factorial,ceil,isqrt
B_E=[F(126,125)];S_E=[F(14929,24000)]
B_D=[];S_D=[]
for fn,bb,ss in [('tilt_integer_tight.log',B_E,S_E),('tilt_integer_shift_tight.log',B_D,S_D)]:
 for line in open(fn):
  if not line.startswith('energy'):continue
  p=line.split();bb.append(F(p[-2]));ss.append(F(p[-1]))
for bb in (B_E,B_D):bb[:]=[q*F(1015,1000)**2 for q in bb]
B_E,S_E,B_D,S_D=map(tuple,(B_E,S_E,B_D,S_D))
def sq_up(x):
 d=2**120;return F(isqrt(ceil(x*d*d))+1,d)
def T(a,E):return sum(F(comb(a,j),factorial(j-1)**2)*E[j-1] for j in range(1,a+1))
from functools import lru_cache
@lru_cache(None)
def fracsub(alpha,e,de):
 if alpha==1:direct=F(7,10)*de
 else:direct=de/(2-alpha)
 return min([direct]+[pow2up(-k*(2-alpha))*de/(2-alpha)+4*pow2up(k*alpha)*e/alpha for k in range(25)])
@lru_cache(None)
def I(a,alpha,E,D):
 if alpha==0:return T(a,E)
 return a*(E[0]+sum(F(comb(a,j),factorial(j-1)**2)*fracsub(alpha,E[j-1],D[j-1]) for j in range(1,a+1)))
@lru_cache(None)
def pow2up(x):
 # positive power exponent rational, certified root via binary search 2^-32 precision
 x=F(x);d=2**32
 target=F(2)**x.numerator*d**x.denominator
 lo,hi=0,ceil(F(2)**ceil(x)*d)
 while lo<hi:
  m=(lo+hi)//2
  if m**x.denominator>=target:hi=m
  else:lo=m+1
 return F(lo,d)
@lru_cache(None)
def projbase(L,alpha):
 if alpha==0:return 400*2**L,0
 if alpha==1:return F(7,10)*L,58
 return pow2up((1-alpha)*L)/(1-alpha),58
for L in [17,19]:
 for R in [24,26,28,30,32,34,36]:
  cand=[]
  for alpha in [F(k,8) for k in range(9)]:
   for beta in [F(k,8) for k in range(9)]:
    def proj(L,R,al,be,E,D):
     base,rk=projbase(L,al)
     if R==0:return base*I(1,be,E,D)+F(rk,2)*I(2,be,E,D)
     return min((base+rk*R)*I(a,be,E,D)/a**R for a in range(2,len(D)+1))
    Bhi=proj(L,R,alpha,beta,B_E,B_D);Slo=proj(L,0,beta,alpha,S_E,S_D)
    Shi=proj(L,R,alpha,beta,S_E,S_D);Blo=proj(L,0,beta,alpha,B_E,B_D)
    val=F(49,4)*(sq_up(Bhi*Slo)+sq_up(Shi*Blo));cand.append((val,alpha,beta))
  z,al,be=min(cand)
  print(L,R,float(z),al,be,flush=True)
