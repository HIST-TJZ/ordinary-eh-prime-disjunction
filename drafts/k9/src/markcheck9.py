"""G218b. Independent lower bounds from the positive sliding integral
with a trapezoid remainder. Also checks the merged directional ledger.
No cubic interpolation or DDE step from twocert is reused."""
from fractions import Fraction as F
from math import comb,factorial
from pathlib import Path
import os,json,sys
sys.set_int_max_str_digits(0)
base=Path(os.environ['KROOT'])/'results'
def load(name):return json.loads((base/(name+'.json')).read_text())
from roughbound import euler,B as EB
import hashlib
def ceil(x,d=1):return -((-x)//d)
def trial(h=4096,R=34,n=15,Q=10**24):
 assert R>=30
 u,v=euler()
 C=(u*u*Q)//(EB*EB);D=ceil(v*v*Q,EB*EB)
 N=R*h;m=2*h
 # f(x)=x for 0<=x<=1. For larger x, x f(x)=2 integral_(x-1)^x f.
 # |f''|<=4 by differentiating x f'= f-2f(x-1).
 # Trapezoid error on one whole unit <=1/(3m^2).
 f=[i*Q//m for i in range(m+1)];summed=[0]
 for i in f:summed.append(summed[-1]+i)
 r=ceil(2*Q,3*m)
 for i in range(m+1,N+1):
  f.append(max(0,(2*(summed[i]-summed[i-m])-f[i-m]-r)//(i-1)))
  summed.append(summed[-1]+f[-1])
 g=[0]
 for i in range(1,N+1):
  g.append(max(g[-1],(2*summed[i]+f[i])//(2*m)-ceil(i*Q,3*m**3)))
 assert F(3172,1000)<F(g[N],Q)<F(3173,1000)
 # Independent decaying tail for normalized differences.
 a=F(2,5);M=3000000
 assert 2*(R+2+a/(1-a))<R*R*(1-a)*a
 tail=(2*M*h*h*Q*a**R*(R+2+a/(1-a))/(1-a)).__ceil__()
 cap=[(M*Q*a**i).__ceil__() for i in range(R+1)]
 p=[0]*h+[min(ceil(Q*Q,g[i])-C,cap[i//h]) for i in range(h,N)]
 def alt(x,high):
  # x[i] bounds a cell. Integrate 2(q+1) exactly, with q from s-1 upwards.
  w=tail+sum((2*(j+h)+1)*x[j] for j in range(N-h,N))
  y=high[:]
  for j in range(N-1,2*h-1,-1):
   w+=(2*j+1)*x[j-h]
   y[j]=min(y[j],ceil(w,j*j))
  return y
 for k in range(n):
  q=alt(p,[D]*N)
  p=alt(q,p)
  assert min(p)>=0 and min(q)>=0 and all(p[i]>=p[i+1] and q[i]>=q[i+1] for i in range(h,N-1))
 mark=load('G217_mark')
 z=F(mark['z']);L=F(mark['D'])
 A=(L-F(1,2))/z;B=L/z-1
 cost=0
 # reverse integral with side panels bounded by beta unimodality
 cc=F(mark['w'])*6*comb(17,6)
 assert cc==F(mark['c'])
 def short(t,k):return t**k*(1-t)**(18-k)
 for i in range((A*h).__floor__(),(B*h).__ceil__()):
  lo=L-z*min(B,F(i+1,h));hi=L-z*max(A,F(i,h))
  assert z<=lo<=hi<=F(1,2)
  m0=max(F(1,2)-lo,1-cc*sum(min(short(lo,m),short(hi,m)) for m in (6,12)))
  cost+=(2*m0*(hi-lo)*(D+p[i])/(lo*z**2)).__ceil__()
 net=(C-q[(h*L/z).__floor__()])/(Q*z*z)-F(cost,Q)
 print('Second trapezoid joint lower',float(net),'original',float(F(mark['low'])),'Gend',float(F(g[-1],Q)),flush=True)
 assert net>=F(mark['low'])
def book():
 p=load('G217_ledger')
 assert len(p['evidence'])==6 and len(p['guards'])==73 and all(v is True for v in p['guards'].values())
 for k,v in p['evidence'].items():assert hashlib.sha256((base/k).read_bytes()).hexdigest()==v
 mark,rev,odd,sw=[load('G217_'+x) for x in ('mark','pair','odd','front')]
 l=F(mark['L'])-F(mark['cost']);b=F(sw['req']);S=F(p['B'])
 e=sum(F(q)*F(u) for q,u in zip(rev['vec'],sw['E'],strict=True))
 c=(F(mark['w'])*(S+e)+F(odd['fee']))*F(1001,500)
 assert 0<b<S and 0<F(p['outer_margin'])<=1-b/S
 assert c<=F(p['total']) and l>=F(p['left']) and 0<F(p['local_margin'])<=F(p['left'])-F(p['total'])
 assert e<=F(p['e'])<=F(1,4) and S==F(11,100) and F(odd['fee'])<=F(1,10**4) and l>=F(14,5)
 assert F(p['theta'])==F(511,512)
 assert F(p['total'])>=F(1001,500)*F(p['beta'])+F(p['odd_both'])
 assert F(p['beta'])>=F(29,8)*(S+F(p['e'])) and F(p['odd_both'])>=F(1001,500)*F(p['odd'])
 assert F(p['local_margin'])>=F(9,25)
 print('73 guards, 6 hashes, recombined fees and two downward margins PASS')
if __name__=='__main__':trial();book()

