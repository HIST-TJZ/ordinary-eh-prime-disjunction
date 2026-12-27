from fractions import Fraction as F
from math import isqrt,ceil,log2
from spline_marked_scan import spline,proj,energy
from spline_exact_energy import pieces,integ,bv
def su(x):return F(isqrt((x.numerator*10**16)//x.denominator)+1,10**8)
def young(P,Q):
 z=Q/P;u=F(max(1,isqrt(z.numerator*10**6//z.denominator)),1000)
 return (u*P+Q/u)/2,u
def choose_m(A,P):
 z=P/A;return max(1,isqrt(z.numerator//z.denominator))
def ceilminuslog2(x):
 n=0
 while F(1,2**n)>x:n+=1
 return n
def profiledata(a,b):
 g=spline(a,b);p=proj(g);pp=pieces(p); B,TV=bv(p)
 return energy(g),energy(g,True),integ(pp,1)[1]+F(1,4),integ(pp,2)[1],B,TV,variation_data(p)
from math import comb
from bernstein_exact_sums import bound_sums
from binomial_KL_excess import kl_excess
from functools import lru_cache
@lru_cache(None)
def sym_sums(a,b,D):return bound_sums(pieces(proj(spline(a,b))),D)
@lru_cache(None)
def broad_sums(s,m,D):
 g=[(F(0),s,[F(-1)*comb(m-1,j)*(-1/s)**j for j in range(m)]),(s,F(1),[F(0)])]
 return bound_sums(pieces(g),D)[0],bound_sums(pieces(proj(g)),D)[2]
def broad_data(s,m):
 g=[(F(0),s,[F(-1)*comb(m-1,j)*(-1/s)**j for j in range(m)]),(s,F(1),[F(0)])]
 p=proj(g);pp=pieces(p);B,TV=bv(p)
 return energy(g),energy(g,True),integ(pieces(g),1)[1]+(s/m)**2,integ(pp,2)[1],B,TV,variation_data(g)
def variation_data(seg):
 from spline_marked_scan import evalp,derivative
 J=F(0);C=F(0);prev=None
 for l,r,p in seg:
  h=derivative(p);h2=derivative(h)
  a=evalp(h,l);b=evalp(h,r)
  if prev is not None:J+=abs(a-prev)
  prev=b
  # polynomial broad m>2 J small; derivative-h derivative maximum bound by sum abs coeff on unit interval
  C=max(C,sum(abs(z) for z in h2))
 return J,C
def Wactual(W0,curv,J,C,D,h,eps):
 sigma2=F(1,4*D)+F(1,4*D*D)
 # L2 Bernstein derivative error, drift+smooth second remainder+hinge jumps
 delta=curv/F(2*D)+C*sigma2/2+J*su(sigma2*(F(2,D)+F(4,isqrt(D))))+eps
 lip=2*curv+1
 # choose dyadic splitting radius; E_err(t)≤min(lip²t²,4delta²).
 vals=[]
 for j in range(1,25):
  t=F(1,2**j);vals.append(lip*lip*t*t/2+4*delta*delta*F(7*j,10))
 we=min(vals)
 return (su(W0)+su(we))**2
def scan(a,b,s,e,delta,w):
 assert F(1)-a+delta+w+s+delta+w+e+e/2 <1
 assert 2*(b+delta+w+e/8)+3*e <1-e-e/2
 print("shape",a,b,s,e,delta,w,flush=True)
 EgA,EhA,WA,EA,BA,TVA,(JA,CA)=profiledata(a,b)
 for m in [2,3]:
  Egb,Ehb,Wb,Eb,Bb,TVb,(JB,CB)=broad_data(s,m)
  for Amp in [F(8),F(12),F(16),F(24)]:
   candidates=[]
   for h in [11]:
    if 2*(2**h-2)*(delta-F(2,2**h-2))**2<20:continue
    D=2**h
    # exact derivative of Bernstein polynomial at0; normalize to desired Amp
    fac= Amp*m/(D*s*(1-(1-F(1,D)/s)**m))
    if fac*s/m>=1:continue
    # base derivative and second derivative energies contract; allow tiny correction ≤1e−4 in norm
    Eg_b=fac**2*Egb;Eh_b=fac**2*Ehb
    Eb0=fac**2*Eb;Wb0=fac**2*Wb;B_b=fac*Bb
    expfloor=int(2*(D-2)*(delta-F(2,D-2))**2)
    kl=[kl_excess(D-2,a,delta,2*BA,w,True),kl_excess(D-2,b,delta,2*BA,w,False),kl_excess(D-2,s,delta,2*B_b,w,False)]
    eps=max(z[0] for z in kl);eps2=max(z[1] for z in kl)
    if eps2>=F(1,10000) or 2*su(max(EhA,Eh_b))*eps2+eps2**2>F(1,100):continue
    Eb_actual=(su(Eg_b)+eps)**2+F(1,10**6)
    Ea_actual=(su(EgA)+eps)**2+F(1,10**6)
    E_sym=(1+2*Ea_actual)/4
    Wsp,_,Es_rad=sym_sums(a,b,D);Wbp,Eb_rad=broad_sums(s,m,D)
    W_B=(su(fac**2*Wbp+(fac*s/m)**2)+2*eps2)**2
    W_S=(su(Wsp+F(1,4))+2*eps2)**2
    # actual compact boundary via exact derivative energy + tiny cutoff correction
    plainA=Ea_actual+F(1,1000);plainB=Eb_actual+F(1,1000)
    shA=EhA+F(1,100);shB=Eh_b+F(1,100)
    # point atom and prime slots charged separately (sum prime pulse ≤.51)
    rC=F(101,100)*4*F(101,100)
    uns=rC*e*(plainA+F(51,100)*shA)+1
    unb=rC*e*(plainB+F(51,100)*shB)+1
    marks=rC/e*(plainA+F(51,100)*e*e*shA)+1
    markb=rC/e*(plainB+F(51,100)*e*e*shB)+1
    cs,us=young(F(uns),markb);cb,ub=young(F(unb),marks)
    # underlying samples exactly; projected continuous mark E + BV Riemann Lipschitz/D
    Es=EA+(BA*BA+BA*TVA)/D
    Eb_mark=Eb0+(B_b**2+B_b*fac*TVb)/D
    for J in range(3,19):
     L=2*J+ceilminuslog2(e/4)
     a0=F(1,100);a1=F(4,100)
     ba=F(101,100)*su(shA)*(2*su(plainB/a0)+4*su(shB*a0))
     bb=F(101,100)*su(shB)*(2*su(plainA/a1)+4*su(shA*a1))
     boundary=(ba+bb)*su(e)*F(1,2**(J+1))
     target=Amp-F(1,64)-boundary-F(1,16)-F(1,128)-F(523,1000)
     if target<=0:continue
     Pb=F(21,20)*(2*(L+1)*Eb_actual+8*W_B)+1;Ps=F(21,20)*(2*(L+1)*E_sym+8*W_S)+1
     U_b=F(2**L,D**2)*(Eh_b/2);U_s=F(2**L,D**2)*(EhA/2)
     for q in range(1,35):
      c_b=F(256,255)*F(1,2**q)*(fac**2*Eb_rad)+257*(2400*2**L*(eps*eps+eps2*eps2)+F(1,2**100))
      c_s=F(256,255)*F(1,2**q)*(Es_rad)+257*(2400*2**L*(eps*eps+eps2*eps2)+F(1,2**100))
      multb=choose_m(c_b,Ps);mults=choose_m(c_s,Pb)
      Pb_un=F(21,20)*(2*2**L*Eb_actual+8*W_B)+1;Ps_un=F(21,20)*(2*2**L*E_sym+8*W_S)+1
      extra=su(F(256,255)*F(1,2**q)*U_b/F(2**L)*Ps_un)+su(F(256,255)*F(1,2**q)*U_s/F(2**L)*Pb_un)
      total=(multb*c_b+Ps/multb+mults*c_s+Pb/mults)/2+extra
      if total<target:
       # score approximate actual outer objective
       candidates.append((6*(h+1)+5*q,h+1,q,L,J,float(boundary),float(total),float(target-total),float(W_B),float(W_S),multb,mults,float(Es),float(Eb_mark),float(U_s),float(U_b)))
       break
   if candidates:
    best=min(candidates);print('m,A',m,float(Amp),'best',best,flush=True)
scan(F(23,100),F(39,100),F(35,1000),F(1,100),F(75,1000),F(1,100))
