"""G218a. Recompute every G217 word by unordered partitions of the
formal logarithm. Uses no source import from the primary price table."""
from fractions import Fraction as F
from math import comb as C, factorial as fact, prod
from collections import Counter
from functools import lru_cache
from pathlib import Path
import os,sys,json
sys.set_int_max_str_digits(0)
def read(x):return json.loads((Path(os.environ['KROOT'])/('results/G217_'+x+'.json')).read_text())
def close(x,y,d):assert d>=0 and d*d>=x+y and (d*d-x-y)**2>=4*x*y
def powcheck():
 p=read('power')
 assert len(p['axis'])==47 and len(p['W'])==23
 for a,row in enumerate(p['axis'],1):
  i,v,H,L,eps,E,J,g=map(F,row)
  j=a+1
  assert i==a and v==4*a and H==(F(7,2) if a==1 else F(980*a+811,400))<=v
  # G121 derivative envelopes, no machine square roots.
  if a>=2:
   assert F(a*a,2*a-1)+F(a,4)<=F(11*a,12)
   assert F(a*a*(a-1)**2,2*a-3)+F(4*a**3,3)<=F(11*a**3,6)
   for e,t,u,r in [(F(11,12),F(11,6),F(3,10),F(49,20)),(F(1,3),F(1),F(3,20),F(87,50))]:
    close(F(4,7)*e/u,F(16,7)*t*u,r)
    assert (r-1)**2>=F(361,100)*t*u
  assert L>1+F(1,j) and 0<eps and eps+2*L<4
  assert E>F(j*j,2*j-1)+F(j,3) and J>F(j*j*(j-1)**2,2*j-3)+j**3
  close(E/eps,4*eps*J,g)
  assert F(101,100)*g*g<(F(27,10)*v)**2
 f=lambda m:4*m if m>0 else 1
 for a,w in enumerate(p['W'],1):
  q=F(2*f(2*a+1)*fact(2*a),fact(2*a+2)*(2*a+2))*F(4,9)
  for k in range(2*a+1):
   q+=F(f(k)*f(2*a-k)*fact(2*a),fact(k+1)*fact(2*a+1-k))
  assert w-1<q<=w and w>=1
 print('G218a: all powers and single-terminal prices verified')
 return [0]+p['W']
W=powcheck()
def partitions(j,p,u):
 if not p:
  if not j:yield ()
  return
 for a in range((j+p-1)//p,min(j-p+1,u)+1):
  for rest in partitions(j-a,p-1,a):yield (a,)+rest
@lru_cache(None)
def logp(j,p):
 vec=[[0,0] for _ in range(j+1)]
 for arr in partitions(j,p,j):
  w=sum(W[x] for x in arr)
  size=fact(2*j)*fact(p)
  count=prod(fact(2*x) for x in arr)*prod(fact(x) for x in Counter(arr).values())
  assert size%count==0
  # multiply numerators prod (1-X^a) then extract X^(i-p) with (1-X)^(-p).
  q=[1]+[0]*j
  for a in arr:
   for t in range(j,a-1,-1):q[t]-=q[t-a]
  for i in range(p,j+1):
   c=sum(y*C(i-t-1,p-1) for t,y in enumerate(q[:i-p+1]))
   assert c>0
   val=i*(size//count)*c
   assert val%p==0
   vec[i][0]+=val//p;vec[i][1]+=w*(val//p)
 return vec
def poly(n,i):
 x={}
 for j in range(i,n):
  for p in range(1,min(i,n-j)+1):
   a,b=logp(j,p)[i]
   x[j,p]=F(a,fact(2*j)),F(b,fact(2*j))
 return x
def check1(row,N,I,h,tri=False):
 assert row['N']==N and row['I']==I and row['tri']==tri
 assert F(row['h'])==h and F(row['Cb'])==4072
 assert F(9,4)*h*(N+1)<1
 x=poly(N//2,I//2)
 if tri:
  y={k:(3*a,3*b) for k,(a,b) in x.items()}
  for (j,p),(a,b) in x.items():
   for (l,q),(s,t) in x.items():
    if j+p+l+q>N//2:continue
    r,u=y.get((j+l,p+q),(0,0));y[j+l,p+q]=r+3*a*s,u+3*(a*t+b*s)
  x=y
 q=g=F(0);od=F(0)
 assert len(x)==len(row['rows'])
 for j,p,l,a,b,pr,hd in row['rows']:
  u,v=x.pop((j,p))
  assert u*fact(2*j)==a and v*fact(2*j)==b and l==N-2*j-2*p
  M=l+2*p-1
  top=h**(2*j)*4072*fact(N-1)/fact(M)
  if l:
   # Rectangle after integrating the l head powers, exact CDF as independent upper check.
   ph=sum(C(M,s)*(5*h)**s*(1-5*h)**(M-s) for s in range(l,M+1))
   assert 0<ph<=F(pr)==min(1,F(fact(M),fact(l)*fact(2*p-1))*(5*h)**l)
   assert F(hd)==F(1003,1000)+F(2503,1000)*h*M/(l-1)
  else:
   assert F(pr)==1 and not F(hd)
   ph=1
  od+=top*v*F(27,10)*ph
  g+=top*u*F(hd);q+=top*v*F(27,10)*F(pr)
 assert not x and F(row['good'])==g and F(row['bad'])==q>=od and F(row['fee'])==g+q
 return g+q
def two(p,N,i,h):
 a=check1(p['near'],N,i,h)+check1(p['far'],N,N-i,h)
 assert a==F(p['fee'])
 return a

def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def mul(a,b):return (a[0]*b[0],a[0]*b[1]+a[1]*b[0])
def sca(r,a):return (r*a[0],r*a[1])
empty=(F(0),F(0));unit=(F(1),F(0))
def bern(k):
 z=[F(1)]
 for n in range(1,k+1):
  z.append(-sum(C(n+1,i)*v for i,v in enumerate(z))/(n+1))
 return z
B=bern(32)
def zeta(j):return abs(B[2*j])*F(4**j,fact(2*j))
def iv(j):return F(2-4**j,fact(2*j))*B[2*j]
def hyp(j):return F(1,fact(2*j+1))
def raw(j):return (F(1,fact(2*j)),F(W[j] if j else 1,fact(2*j)))
def verify_series():
 a=read('series')
 assert list(map(F,a['inv']))==[iv(k) for k in range(17)]
 assert list(map(F,a['hyp']))==[hyp(k) for k in range(17)]
 assert list(map(F,a['zeta']))==[zeta(k) for k in range(1,17)]
 # Recompute the centered cosine multiplier through all alternating boundary jets.
 for k in range(1,17):
  assert sum(iv(a)*hyp(k-a) for a in range(k+1))==0
  for l in range(1,k+1):assert sum(iv(k-a)*hyp(a-l) for a in range(l,k+1))==int(l==k)
  assert 2*sum(a*iv(a)*hyp(k-a) for a in range(k+1))==(-1)**k*zeta(k)
 # Enumerate every exponent step of the inequality h_(d+1) <= j/(d+1)*max*y*h_d
 for p in range(1,6):
  a=5-p
  def tuples(m,r):
   if r==1:yield (m,);return
   for t in range(m+1):
    for tail in tuples(m-t,r-1):yield (t,)+tail
  from collections import defaultdict
  got=defaultdict(int)
  for v in tuples(a,p):
   assert sum(j+1 for j in v)==5
   for k in range(p):got[v[:k]+(v[k]+1,)+v[k+1:]]+=v[k]+1
  assert got=={x:a+1 for x in tuples(a+1,p)}
 print('G218a Bernoulli, Fourier boundary jets, all opposite-sign exponents PASS')
@lru_cache(None)
def slot(j,i):
 a=empty
 for b in range(i+1):a=plus(a,sca(abs(iv(b)),raw(j-b)))
 return (zeta(j),a[1]) if i==j else a
@lru_cache(None)
def power(j,i,p):
 # B^p by a last-slot recurrence. Log normalization i/p is applied only at the end.
 if p==0:return unit if not j and not i else empty
 if p>i or i>j:return empty
 v=empty
 for a in range(1,j+1):
  for b in range(1,min(a,i)+1):
   d=power(j-a,i-b,p-1)
   if d!=empty:v=plus(v,mul(d,slot(a,b)))
 return v
@lru_cache(None)
def center(j,i,p):
 if p:return sca(F(i,p),power(j,i,p))
 return (zeta(j)/2,0) if i==j>0 else empty
def uncenter(j,i,p):
 if not 1<=p<=i<=j:return empty
 return sca(F(1,fact(2*j)),logp(j,p)[i])
@lru_cache(None)
def xi(j,i,p):
 # Coefficient solution of (1+Y)Xi = Euler(T) + (T-1)D' using positive tables.
 if i>j or i<=0 or p<0:return empty
 t=(i*hyp(i),F(0)) if not p and i==j else empty
 for k in range(1,i):
  t=plus(t,sca(hyp(k),center(j-k,i-k,p)))
 if p:
  for a in range(1,j+1):
   for b in range(1,min(a,i)+1):
    t=plus(t,mul(raw(a),xi(j-a,i-b,p-1)))
 return t
def fix(j,i,p):
 v=xi(j,i,p)
 for a in range(1,j+1):v=plus(v,sca(a,mul(raw(a),xi(j-a,i,p-1))))
 return v
def tab(q,N,I,h,cut):
 assert F(q['h'])==h and q['N']==N and q['I']==I and F(q['Cb'])==4072 and q['cut']==cut
 assert 9*(N+1)*h<4 and F(q['c1'])*(1-F(1,cut))>F(1001,500)
 a={(key,j,p):(l,F(v),F(w),F(s),F(b))for key,j,p,l,v,w,s,b in q['table']}
 assert len(a)==len(q['table'])
 diag={};pol=[F(0)]*(N+1)
 for j in range(1,N//2):
  for p in range(0,N//2-j+1):
   l=N-2*j-2*p
   for key,coef in [('D' if j==I//2 else 'near',center(j,I//2,p)),('far',uncenter(j,(N-I)//2,p)),('X',fix(j,I//2,p) if not l else empty)]:
    if not coef[0]:continue
    o,v,w,r,z=a.pop((key,j,p));assert (v,w)==coef and o==l
    m=N-2*j-1
    c=4072*F(fact(N-1),fact(m))
    nd=F(1003,1000) if l else F(0)
    nc=F(q['c1'])*m/(l-1) if l else F(0)
    pol[2*j]+=c*v*nd;pol[2*j+1]+=c*v*nc
    assert r==(nd+h*nc)*c*v*h**(2*j)
    if p:
     d=F(27,10)*c*w*C(m,l)*cut**l
     pol[2*j+l]+=d
     assert z==d*h**(2*j+l)
    else:assert not z
    if key=='D':diag[p]=r
 assert not a and list(map(F,q['vec']))==pol
 val=sum(b*h**k for k,b in enumerate(pol))
 assert val==F(q['fee'])
 return val,diag,pol
def run():
 verify_series()
 g,r,o=map(read,['front','pair','odd'])
 f=F(1001,509000);D=10*f;h=5*f/4
 q=g['front']
 a,d,_=tab(q['first'],30,10,h,5);b,e,_=tab(q['second'],32,12,h,5)
 v=F(3,2)/(30*31*h*h)
 assert F(q['v'])==v and len(d)==6 and len(e)==7
 s=a+v*b-2*sum(min(d[i],v*e[i]) for i in d)
 assert s==F(q['fee'])
 l=two(g['lower'],48,24,2*h)
 def pr(n,k,x):return sum(C(n-1,j)*x**j*(1-x)**(n-1-j) for j in range(k,n))
 def moment(j):
  def x(n,k):return F(C(n-1,k-1),C(n+j-1,k+j-1))*(pr(n+j,k+j,D)-pr(n+j,k+j,D/2))
  return x(30,10)+v*x(32,12)
 mm=list(map(moment,range(20)))
 m=[a-2*b for a,b in zip(mm,mm[1:])]
 W=m[0]
 assert F(g['W'])==W and (s+l*(1+v))/W==F(g['req'])<F(11,100)
 assert F(101,100)*(10*C(29,10)*D**10+v*12*C(31,12)*D**12)/W==F(g['tr'])<32
 _,_,p=tab(r,18,6,h+D,4)
 for b,name in [(0,'E0'),(D/2048,'E')]:
  u=[sum(C(j,k)*m[k]*(h+b)**(j-k) for k in range(j+1))/W for j in range(19)]
  assert u==list(map(F,g[name]))
  e=sum(q*t for q,t in zip(p,u,strict=True))
  assert e==F(r['priced' if b else 'smooth'])
 t=check1(o['cube'],30,10,h,True);z=F(137,1000)
 den=6*29*28*C(27,9)*C(18,9)*(z*z*(1-2*z))**10
 assert den==F(o['den']) and t*32/den==F(o['fee'])<F(1,10**4)
 print('Independent logarithm, true p, J correction, both residues, incomplete beta and all window moments PASS',float(F(g['req'])),float(e),float(t*32/den))
if __name__=='__main__':run()

