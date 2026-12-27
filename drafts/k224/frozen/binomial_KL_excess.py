from fractions import Fraction as F
from spline_exact_energy import log_interval

def kl_excess(n,knot,delta,B2,w,left=False):
 # use node deviation K/n with shift≤2/n in threshold
 p=knot- F(2,n) if left else knot+ F(2,n)
 x=knot-delta if left else knot+delta
 assert 0<p<1 and 0<x<1
 kl=p*log_interval(p/x)[0]+(1-p)*log_interval((1-p)/(1-x))[0]
 rat=p*(1-x)/(x*(1-p)) if left else x*(1-p)/(p*(1-x))
 slope=log_interval(rat)[0];assert slope>0
 tail=F(10,27)**int(n*kl);beta=1/(n*slope)
 return B2*tail*(beta+3*beta**2/w),B2*tail*(1+6*beta/w+13*beta**2/w**2),int(n*kl),float(beta)
if __name__=='__main__':
 from spline_marked_scan import *
 from spline_exact_energy import bv
 D=2048;n=D-2;delta=F(75,1000);w=F(1,100);s=F(35,1000);a=F(23,100);b=F(39,100);Amp=F(12)
 fac=Amp*2/(D*s*(1-(1-F(1,D)/s)**2));g=spline(a,b);BA=2*bv(proj(g))[0];BB=fac/s
 for knot,B2,left in [(a,BA,True),(b,BA,False),(s,BB,False)]:print(knot,[float(x) for x in kl_excess(n,knot,delta,B2,w,left)])
