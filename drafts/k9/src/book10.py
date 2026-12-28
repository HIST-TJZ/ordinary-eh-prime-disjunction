"""G208, private finite K10 candidate. Only the displayed finite
inequalities are asserted. This file does not prove any analytic source."""
from evenbare import *
from pure_cert import one as power
from twocert import lower
def cover(z,N,i,w,level):
 c=w*F(factorial(N-1),factorial(i-1)*factorial(N-i-1))
 @lru_cache(None)
 def pos(x):return x**i*(1-x)**(N-i), x**(N-i)*(1-x)**i
 def extra(l,r):return 2-2*c*sum(min(a,b) for a,b in zip(pos(l),pos(r)))
 v,a=lower(z,level,2048,36,12,4096,extra)
 a.update(N=N,i=i,w=w,c=c)
 return v,a
def powers(n):
 p=[]
 for a in range(1,n+1):
  j=a+1;L,u,E,J,g=power(j,F(1,j),ratio=F(1))
  # G121 (uniform) for a>=2; V1=7/2 suffices.
  H=F(7,2) if a==1 else F(49*a,20)+F(811,400)
  assert H<=V(a) and F(101,100)*g*g<(V(a)*cap)**2 and 2*L+u<4
  p.append((a,V(a),H,L,u,E,J,g))
 return dict(axis=p,W=[W(a) for a in range(1,(n+1)//2)])
def rows_ok(y):
 N=y['N'];I=y['I']
 if N%2 or I%2 or not 0<I<N:return False
 return all(j>=I//2 and 1<=p<=j and p<=(I if y['tri'] else I//2) and 2*(j+p)+l==N and l>=0 and l%2==0 and
            0<a<=v and 0<pr<=1 and ((l==0 and pr==1 and hd==0) or (l>0 and hd>1))
            for j,p,l,a,v,pr,hd in y['rows'])
def run():
 K=10;t=13;ell=13;L=F(49,50);z=F(137,1000);w=F(4);B=F(1,10);tr=32
 f,b,D,h0,h,Cb=geo(t,K,ell);d=D/2
 N=26;i=8;nn=52;ii=14;fl=24;k=10
 r,g=front(nn,ii,fl,h0,Cb,D,True)
 e,y=pair(N,i,h,Cb,True)
 v,a=odd(k,z,h0,Cb,tr,True)
 net,j=cover(z,N,i,w,L);p=powers(51)
 raw=dict(front=g,pair=y,odd=a,mark=j,power=p)
 ids={('G208_'+key+'.json'):dump('G208_'+key,x) for key,x in raw.items()}
 req=up(r,116);beta=up(w*(B+up(e,118)),114);odd_fee=up(v,114)
 total=up(2*C*beta+up(2*C*odd_fee,110),110);ratio=up(req/B,110);margin=down(net-total,106)
 heads=[q[side] for q in (g['main'],g['floor'],y) for side in ('near','far')]+[a['cube']]
 flags=dict(
 ordinary=F(1,2**K)<f<1,theta=1-F(1,2**K)==F(1023,1024),
 level_f=L<1-D-f,level_end=L<(1-D)*(1-F(1,2**K)),
 forward=1-f<1-F(1,2**K),reverse=1-D-f<(1-D)*(1-F(1,2**K)),
 real=0<2*b<d<D<F(1,6) and D==2*d,aux=0<100*b<z<F(1,3),
 width=h0==f+2*b and h==D+h0,Cb=Cb==(2**K-3)*ell==C/b,
 rank_band=5*h<z and 10*z>1,band=D==13*f and ell==13,
 head=R==F(9,4) and cap>=F(181,100),head_strict=(cap+F(999,1000))*(1-1/R)>2*C,
 good1=F(1003,1000)+F(999,1000)==2*C,
 good2=(F(1003,1000)+F(2503,5000)+F(999,1000))*F(4,5)>2*C,
 support_front=(nn+1)*h0*R<1,support_floor=(2*fl+1)*(2*h0)*R<1,
 support_pair=(N+1)*h*R<1,support_odd=(3*k+1)*h0*R<1,
 support_total=all((o['N']+1)*o['h']*R<1 for o in heads),
 retained=all(o['Cb']==Cb and o['h']>0 for o in heads),
 occ=all(rows_ok(o) for o in heads) and len(heads)==7,
 no_gauge=all(o['good']+o['bad']==o['fee'] and o['bad']>0 for o in heads),
 axes=len(p['axis'])>=max(o['N']-1 for o in heads),
 vpay=all(0<H<=V(q)==v for q,v,H,*rest in p['axis']),
 vpure=all(F(101,100)*G*G<(V(q)*cap)**2 and 2*l+u<4 for q,v,H,l,u,E,J,G in p['axis']),
 W=len(p['W'])==25 and min(p['W'])>=1 and max(o['N']//2-1 for o in heads)<=25,
 front=(nn,ii,fl)==(52,14,24) and 0<ii<=nn//2,
 switch=0<r<=req<B,switch_band=g['h0']==h0 and g['D']==D and g['Cb']==Cb,
 weight=0<g['W']<1 and g['c']==ii*comb(nn-1,ii),
 front_main=g['main']['N']==nn and g['main']['I']==ii and g['main']['h']==h0,
 floor=g['floor']['N']==2*fl and g['floor']['I']==fl and g['floor']['h']==2*h0,
 front_parts=g['main']['fee']+g['floor']['fee']==r*g['W'],
 floor_cost=0<g['floor']['fee']<g['W']/10**7,
 swap=1<g['tr']<tr and g['tr']*g['W']==F(101,100)*g['c']*D**ii,
 role=y['N']==N and y['I']==i and y['h']==h,unbinned=y['Cb']==g['Cb']==Cb,
 reverse_pair=0<e==y['near']['fee']+y['far']['fee']<F(1,10),
 odd_tr=a['k']==k and a['tr']==tr and a['cube']['I']==k and a['cube']['N']==3*k,
 odd_h=a['cube']['tri'] and a['cube']['h']==h0,
 odd_z=a['z']==z and a['den']==6*F(factorial(3*k-1),factorial(k-1)**3)*(z*z*(1-2*z))**k>0,
 odd=0<a['cube']['fee']*tr==v*a['den'] and v<=odd_fee<F(1,10**6),
 odd_both=2*C*odd_fee<F(1,256),mark_level=F(j['z'])==z and F(j['D'])==L,
 mark_order=j['N']==N and j['i']==i and j['w']==w,
 mark_beta=j['c']==w*i*comb(N-1,i),
 sieve=j['H']==2048 and len(j['hist'])==j['I']==12 and j['R']==36 and j['panels']==4096,
 delay=j['delay']['step']==4096 and j['delay']['der']<=32768 and 3172*j['B']<1000*j['delay']['Gend']<3173*j['B'],
 smin=(L-F(1,2))/z>3,smax=L/z<j['R'],
 lower=F(j['L'])-F(j['cost'])>=net>3,
 beta=beta>=w*(B+e),combine=total>=2*C*(beta+odd_fee) and total<F(8,5),
 outer=0<1-ratio<=1-r/B,local=0<margin<=net-total)
 assert all(flags.values()),[k for k,v in flags.items() if not v]
 book=dict(version='G208',status='private K10 finite candidate only. G081, even cosine spectrum, actual arithmetic, EH passage, limits and full Lean unproved.',
  K=K,theta=1-F(1,2**K),ell=ell,t=t,f=f,b=b,h0=h0,h=h,Cb=Cb,D=D,d=d,level=L,z=z,N=N,i=i,w=w,R=R,cap=cap,
  req=req,B=B,outer_ratio=ratio,outer_margin=1-ratio,transfer=tr,e=up(e,118),beta=beta,odd=odd_fee,odd_both=up(2*C*odd_fee,110),
  total=total,left=net,local_margin=margin,guards=flags,evidence=ids)
 # Ensure displayed e, beta, total and both odd can also be combined.
 assert beta>=w*(B+book['e']) and total>=2*C*beta+book['odd_both']
 sha=dump('G208_ledger',book)
 print('G208 K10',len(flags),'guards',len(ids),'hashes SHA256',sha)
 print('r',float(r),'B',float(B),'e',float(e),'tr',float(g['tr']),'odd2',float(book['odd_both']))
 print('outer margin',float(1-ratio),'L',float(net),'U',float(total),'strict margin',float(margin),margin)
 print('words',sum(len(y['rows']) for y in heads),'powers',len(p['axis']))
if __name__=='__main__':run()
