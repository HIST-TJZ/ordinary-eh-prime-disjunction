from math import ceil
import sys
sys.path.insert(0,'.')
src=open('spline_a5_r316.py').read()
exec(src[:src.index('def scan(')])
def gate():
 a,b,s,e,delta,w=F(23,100),F(39,100),F(35,1000),F(1,100),F(75,1000),F(1,100)
 m=3;Amp=F(24);D=2048;L=17;J=4
 EgA,EhA,WA,EA,BA,TVA,(JA,CA)=profiledata(a,b)
 Egb,Ehb,Wb,Eb,Bb,TVb,(JB,CB)=broad_data(s,m)
 fac=Amp*m/(D*s*(1-(1-F(1,D)/s)**m))
 Eg_b=fac**2*Egb;Eh_b=fac**2*Ehb;B_b=fac*Bb
 kl=[kl_excess(D-2,a,delta,2*BA,w,True),kl_excess(D-2,b,delta,2*BA,w,False),kl_excess(D-2,s,delta,2*B_b,w,False)]
 eps=max(z[0] for z in kl);eps2=max(z[1] for z in kl)
 Eb_actual=(su(Eg_b)+eps)**2+F(1,10**6)
 Ea_actual=(su(EgA)+eps)**2+F(1,10**6)
 E_sym=(1+2*Ea_actual)/4
 Wsp,_,Es_rad=sym_sums(a,b,D);Wbp,Eb_rad=broad_sums(s,m,D)
 W_B=(su(fac**2*Wbp+(fac*s/m)**2)+2*eps2)**2
 W_S=(su(Wsp+F(1,4))+2*eps2)**2
 plainA=Ea_actual+F(1,1000);plainB=Eb_actual+F(1,1000)
 shA=EhA+F(1,100);shB=Eh_b+F(1,100)
 a0=F(1,100);a1=F(4,100)
 ba=F(101,100)*su(shA)*(2*su(plainB/a0)+4*su(shB*a0))
 bb=F(101,100)*su(shB)*(2*su(plainA/a1)+4*su(shA*a1))
 boundary=(ba+bb)*su(e)*F(1,2**(J+1))
 target=Amp-F(1,64)-boundary-F(1,16)-F(1,128)-F(1,4)
 Pb=F(21,20)*(2*(L+1)*Eb_actual+8*W_B)+1;Ps=F(21,20)*(2*(L+1)*E_sym+8*W_S)+1
 Pb_un=F(21,20)*(2*2**L*Eb_actual+8*W_B)+1;Ps_un=F(21,20)*(2*2**L*E_sym+8*W_S)+1
 U_b=F(2**L,D**2)*(Eh_b/2);U_s=F(2**L,D**2)*(EhA/2)
 resid=257*(2400*2**L*(eps*eps+eps2*eps2)+F(1,2**100))
 k=F(256,255)
 # main even broad/sym V/U, independent partner
 coeffs=[(k*fac**2*Eb_rad,Ps,resid,394),(k*Es_rad,Pb,resid,353),(k*U_b/F(2**L),Ps_un,F(0),373),(k*U_s/F(2**L),Pb_un,F(0),573)]
 # choose fixed integer Young at reference B=dy8 and separate I0 weight calibrated closer actual.
 out=[]
 for Bscale in [F(1),F(3,2),F(2),F(5,2),F(3)]:
  for Ifrac in [F(1,2),F(3,5),F(7,10),F(4,5)]:
   mult=[]
   for c,P,r,h in coeffs:
    ref=F(1,256)*Bscale*((1-Ifrac)+Ifrac*F(h,450))
    mult.append(choose_m(c*ref+r,P))
   L0=sum(m*c/2 for m,(c,P,r,h) in zip(mult,coeffs))
   L1=sum(m*c*h/2 for m,(c,P,r,h) in zip(mult,coeffs))
   C=sum((m*r+P/m)/2 for m,(c,P,r,h) in zip(mult,coeffs))
   # choose exact small rounding to simplify budget
   T=target-C
   if T<=0:continue
   # permissible I0*(L1/L0)+common ≤T/L0 ; use exact outward dyadic coarse
   hbar=L1/L0;Bbar=T/L0
   hh=ceil(hbar*1000)/F(1000);bb=F(Bbar.numerator*2**40//Bbar.denominator,2**40)
   out.append((bb,hh,mult,T))
 return out
if __name__=='__main__':
 for b,h,m,T in gate():print(float(b),float(h),m,float(T))
