from fractions import Fraction as F
from math import ceil
def dy(k):return F(2)**(-k)
def clog(x):
 k=x.numerator.bit_length()-x.denominator.bit_length()
 return k if F(2)**k>=x else k+1
def run(G,q,r,B,D,A,peak,reserve,scale=F(1),third=27,fmin=64):
 b,d=dy(B)*scale,dy(D)*scale
 B,D=clog(1/b),clog(1/d)
 s=b+2*d
 def cap(m,N,s,c,H,lnH): return max(2*c*H,c*H+2*c*c*(1+F(7,10)*m-lnH))+4*H**3*N*s
 N=2**(G-1)+r
 I=3*N*N*384*A*s*s/b*cap(D,N,s,(F(201,100)*b+2*d)/s,16,F(27,10))
 E=F(256,253)*640000*A*b*(2+B)
 main=F(51,10000)
 if I+E>=main:return None
 target=(main-I-E)*d*(1-3*d)/2
 CF=F(4297);C1=F(59671)
 P=(F(8,5)+F(5536,5)*b)*CF+16*b*C1
 best=None
 for u in range(B+D+q+clog(F(A)),B+D+q+clog(F(A))+45):
  nlarge=max(D+1,u+4-D)
  mass=F(7,10)*(nlarge-2)+1
  k=ceil(mass)+2
  assert F(1000*k,1000*k-1)*mass/k <1
  reserve_bound=F(17,2)*F(25,12)*F(11,4)*k/F(999,1000)
  c4=P*reserve_bound/b+2
  t=dy(u)
  face=A/b*3*t/(1-2*d);thr=70*d*t*t/b**3
  left=target-face-thr
  if left<=0:continue
  lo,hi=2,900
  def oddbase(K):
   n=2**K-3;fine=F(1001,1000*n);nf=(n-1).bit_length()
   return A*fine*(15*cap(nf,6,fine,F(3),26,F(3))+20*(9+4*26**3*6*fine))/120,fine,n
  while lo<hi:
   kk=(lo+hi)//2;od,fine,n=oddbase(kk)
   if 8*c4*od<left*left and fine<=t/400:hi=kk
   else:lo=kk+1
  K=lo;od,fine,n=oddbase(K)
  W=left/(2*od)
  pay=face+thr+2*c4/W+W*od
  if pay>=target:continue
  assert n+2<2**K
  cand=(K,n,B,D,u,clog(W),float((I+E)/main),float(pay/target),str(b),str(d),str(W))
  if best is None or cand<best:best=cand
 return best
if __name__=='__main__':
 for G,q in [(12,8)]:
  best=None
  for B in range(51,58):
   for diff in range(0,4):
    for scale in [F(k,64) for k in range(64,128)]:
     z=run(G,q,32,B,B+diff,F(27,2),37,20,scale,fmin=2)
     if z and (best is None or z<best):
      best=z;print('NEW',G,q,best,flush=True)
  print('FINAL',G,q,best,flush=True)
