from fractions import Fraction as F
from math import factorial,isqrt,ceil,comb
from poisson_higher_struct_r363 import poly,deriv,shift
from poisson_gamma_simplex_r364 import gamma_mom
from poisson_mix_struct_r366 import mixpoly,gamma_mix
import sys
sys.path.insert(0,'../C-tail')
from poisson_moments import mh,logup
def su(x):
 x=F(x);D=2**80
 return F(isqrt(x.numerator*D*D//x.denominator)+1,D)
def expm_bounds(x):
 x=F(x);p=F(1);s=p;nmax=max(200,ceil(2*x)+100)
 for n in range(1,nmax+1):p*=x/n;s+=p
 tail=p*x/(nmax+1)/(1-x/(nmax+2))
 return 1/(s+tail),1/s
R=F(101,100)
def gate(k,lam,c,c0,Lx=15,alp=None,m=5):
 lam=F(lam);c=F(c);c0=F(c0);sig=c/lam;a=F(1001,1000)*sig;aa=a*F(10001,10000);rho=c0/lam;x0=F(1,2)-aa;xhi=F(1,2)-a
 p=poly(k) if alp is None else mixpoly(k,alp);ee=shift(p,F(1),F(1));e=[z*x0**(1-i) for i,z in enumerate(ee)];err=[abs(z*(x0**(1-i)-xhi**(1-i))) for i,z in enumerate(ee)]
 def en(q,j):
  q=deriv(q,j)
  return sum(v*w*aa**(i+j+1)/F(i+j+1) for i,v in enumerate(q) for j,w in enumerate(q))
 A1=F(1002,1000)*(su(en(e,1))+su(en(err,1)))**2;A2=F(1002,1000)*(su(en(e,2))+su(en(err,2)))**2
 gam=[(gamma_mom(k,r,a)[0] if alp is None else gamma_mix(k,r,a,alp)) for r in range(2,2*k+1,2)]
 ep=expm_bounds(c)[0];epi=expm_bounds(c*F(9999,10000))[1]
 cm=c*F(9999,10000)
 Kin=epi**2*lam**3*m*m/(cm*(2*m-1))
 cross=2*lam**3*epi*m/cm*min(F(factorial(m-1))/cm**(m-1),c/m)
 B1=F(1002,1000)*lam/2;B2=F(1004,1000)*(lam**3/2+Kin+cross)
 def fb(s):
  x=lam*s;A=lam**3/2
  if x>=1:return 2*su(s*F(1004,1000))*(su(A)*(1-x/6+x*x/30)+su(Kin))
  cp=sum(F(comb(m-1,j)*factorial(j),2*(m-1-j)+1)*x**(m-1-j) for j in range(m))
  # Use downward sqrt(A) for denominators, upper scale for positive factors.
  a_lo=F(isqrt(A.numerator*2**160//A.denominator),2**80)
  return 2*su(s*F(1004,1000))*(su(A)*(1-x/6+x*x/30)+Kin/(2*a_lo*(1-x/2))+lam**3*epi*m/cm**m/a_lo*cp)
 ra=F(round(float(su(A1/A2))*500000),10**6);s=F(67,100)/lam
 corr=2*R*(su(A1/ra)+2*su(ra*A2))*(su(B1/s)+fb(s))
 K1=epi**2*lam*(c/(2*m+1)+F(1,2))*F(1002,1000);K2=F(1004,1000)*(epi**2*lam**3/2+Kin)
 btail=expm_bounds(F(2,5)*lam)[1]
 H1=(lam+40)**2*btail/(2*lam);H2=(lam*lam+80*lam+2800)**2*btail/(2*lam)
 K01=(su(K1)+su(H1))**2;K02=(su(K2)+su(H2))**2;sK=F(round(float(su(K01/K02))*500000),10**6)
 wK=(F(998,1000)-F(1,2)-3*sK)/2;w0=(F(998,1000)-2*sig-4*rho)/2
 edge=F(1,10**6);assert a-sig>2*edge and min(wK,w0)>0
 K0=R/(2*wK)*(su(R*K01/sK)+2*su(R*sK*K02))
 signed=F(999,1000)*lam;PF=R*R/(w0*rho);sm=R/(2*w0)*su(R)*fb(rho)
 H=F(1,2)*su(8*F(17,2)*(H1+F(3,10)*H2)*PF)
 left=signed-corr-K0-sm-H-F(1,8)
 M2,M3,Ncap=(82313,10961614,135) if lam==65 else (96675,13840883,145) if lam==70 else (1877491,381932141,205)
 Cs=[];hs=[];bounds=[];widths=[]
 for r,gamma in zip(range(2,2*k+1,2),gam):
  q=r-1;T=F(q,r);room=F(998,1000)-T-2*sig
  if room<=0:return
  sx=min(s,room/6);rhoX=F(1,2**Lx);rhoY=F(1,2**35)
  wM=room/2;wX=(room-3*sx)/2;wY=(room-3*rhoY)/2
  absB=R/wX*su(R)*(su(B1/sx)+fb(sx));smallB=R/wY*su(R)*fb(rhoY)
  boundX=F(q,factorial(q))*rhoX*T**(q-1)*absB;boundY=T**q/F(factorial(q))*smallB
  bound=gamma*(boundX+boundY);left-=bound;bounds.append(bound);widths.append((wM,wX,wY,sx))
  Pr=R/wM*B1*(F(7,10)*Lx)**q/factorial(q)
  Cr=gamma*gamma*Pr/(factorial(r)*factorial(2*r-1));hr={2:25,4:649}[r]
  Cs.append(Cr);hs.append(hr)
 Cs.append(PF*lam/16);hs.append(M2)
 best=None
 for ratio in [F(i,20) for i in range(1,201)]:
  z=ratio/M2;S=sum(su(ci*(1+z*hi)) for ci,hi in zip(Cs,hs));common=(left/S)**2
  Y=[max(1,round(float(su(ci/(common*(1+z*hi)))/2))) for ci,hi in zip(Cs,hs)]
  h=F(sum(y*hi for y,hi in zip(Y,hs)),sum(Y));bar=(left-sum(ci/(4*y) for ci,y in zip(Cs,Y)))/sum(Y)
  hh=ceil(h);bb=F(bar.numerator*2**40//bar.denominator,2**40);score=bb**5/F(hh)**3;zz=(score,bb,hh,Ncap,Y)
  if best is None or score>best[0]:best=zz
 print('PARAM',k,alp,lam,c,c0,'Lx',Lx,'a,sig,rho',a,sig,rho,'edge',edge,'focus w/Kw',w0,wK,'cuts',ra,s,sK,flush=True)
 print('RANK gamma',*[float(x) for x in gam],'C',*[float(x) for x in Cs],'h',hs,'exact widths',widths,flush=True)
 print('FEES',*[float(x) for x in [signed,corr,K0,sm,H]],'boundaries',*[float(x) for x in bounds],'left',float(left),flush=True)
 print('RESULT',float(best[0]),'Bbar',best[1],float(best[1]),'hbar',best[2],'Ncap',best[3],'Y',best[4],'M2',M2,'M3/M2',float(M3/M2),flush=True)
 return best
if __name__=='__main__':
 gate(2,65,F(9,2),F(3,50),15,F(21,25),5)
 gate(2,65,F(9,2),F(3,50),15,F(21,25),4)
