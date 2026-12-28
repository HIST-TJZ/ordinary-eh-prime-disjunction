"""G217. Private finite K9 arithmetic and algebra ledger. Unproved:
real source, spectrum, integration / transport through ordinary EH and full Lean.
All output fees combine upward with the displayed upper inputs."""
from matcheven import *
from book10 import cover,powers,rows_ok
def shared(s):
 N=s['N'];I=s['I'];a=s['table']
 return bool(a) and all(
  2*(j+p)+l==N and l>=0 and j>=I//2 and p>=0 and p<=j and
  (v>0 and (w>=v if p else not w)) and u>=0 and b>=0 and
  (k!='X' or l==0) and (k!='D' or j==I//2) and (k!='near' or j>I//2) and
  (k!='far' or j>=(N-I)//2)
  for k,j,p,l,v,w,u,b in a)
def build():
 K=9;t=F(10);ell=8;z=F(137,1000);L=F(977,1000);tau=F(3,2);tr=32;B=F(11,100);bins=1024
 f,b,D,h0,h,Cb=geo(t,K,ell);d=D/2
 N=30;I=10;fl=24;k=10;n=18;i=6;w=F(29,8);cut=4
 u,Q=match(N,I,h0,Cb,tau,True)
 VQ=Q['v'];floor,F0=pair(2*fl,fl,2*h0,Cb,True)
 W0,E0,T0,x=app(N,I,VQ,D,h0,n)
 W1,E,T1,y=app(N,I,VQ,D,h0+D/(2*bins),n)
 r=(u+(1+VQ)*floor)/W0
 A=dict(front=Q,lower=F0,h0=h0,bins=bins,D=D,weight=x,W=W0,tr=T0,E0=E0,E=E,req=r)
 raw,S=pay(n,i,h,Cb,True,cut,9)
 exact=sum(a*y for a,y in zip(S['vec'],E0,strict=True))
 e=sum(a*y for a,y in zip(S['vec'],E,strict=True))
 S.update(smooth=exact,priced=e)
 ot,O=odd(k,z,h0,Cb,tr,True)
 net,M=cover(z,n,i,w,L);P=powers(47)
 Z=dict(inv=[inv(a) for a in range(17)],hyp=[hyp(a) for a in range(17)],zeta=[zeta(a) for a in range(1,17)])
 ids={('G217_'+j+'.json'):dump('G217_'+j,q) for j,q in dict(front=A,pair=S,odd=O,mark=M,power=P,series=Z).items()}
 req=up(r,118);ef=up(e,118);beta=up(w*(B+ef),114);odd_fee=up(ot,114)
 two=up(2*C*odd_fee,110);total=up(2*C*beta+two,110);ratio=up(req/B,110);margin=down(net-total,106)
 q=Q['first'];p=Q['second'];sets=[q,p,S];rest=[F0['near'],F0['far'],O['cube']]
 flags=dict(
 ordinary=F(1,2**K)<f<1,theta=1-F(1,2**K)==F(511,512),
 level_f=L<1-D-f,level_end=L<(1-D)*(1-F(1,2**K)),
 forward=1-f<1-F(1,2**K),reverse=1-D-f<(1-D)*(1-F(1,2**K)),
 real=0<2*b<d<D<F(1,6) and D==2*d,aux=0<100*b<z<F(1,3),
 width=h0==f+2*b and h==D+h0,Cb=Cb==(2**K-3)*ell==C/b,
 rank_band=5*h<z and 10*z>1,band=D==10*f and ell==8,
 head=R==F(9,4) and cap>=F(181,100),head_strict=(cap+F(999,1000))*(1-1/R)>2*C,
 good1=F(1003,1000)+F(999,1000)==2*C,
 good2=(F(1003,1000)+F(2503,5000)+F(999,1000))*F(4,5)>2*C,
 cap_all=all(s['c0']==F(1003,1000) and s['c1']*(1-F(1,s['cut']))>2*C and s['cut']>=R for s in sets),
 support_front=(N+3)*h0*R<1,support_floor=(2*fl+1)*(2*h0)*R<1,
 support_pair=(n+1)*h*R<1,support_odd=(3*k+1)*h0*R<1,
 support_total=all((o['N']+1)*o['h']*R<1 for o in sets+rest),
 preserved=all(o['Cb']==Cb and o['h']>0 for o in sets+rest),
 floor_odd=all(rows_ok(o) and o['good']+o['bad']==o['fee'] for o in rest),
 occ=all(shared(s) for s in sets),
 rows=all(sum(u+b for *args,u,b in s['table'])==sum(s['parts'].values())==s['fee'] for s in sets),
 axes=len(P['axis'])>=max(o['N']-1 for o in sets+rest),
 vpay=all(0<H<=V(a)==v for a,v,H,*rest in P['axis']),
 vpure=all(F(101,100)*G*G<(V(a)*cap)**2 and 2*l+t<4 for a,v,H,l,t,E1,J,G in P['axis']),
 W=len(P['W'])==23 and min(P['W'])>=1 and max(o['N']//2-1 for o in sets+rest)<=23,
 gauge=all(sum(hyp(k)*inv(j-k) for k in range(j+1))==int(j==0) for j in range(17)),
 sign=all(inv(a)*(-1)**a>0 and zeta(a)>0 for a in range(1,17)),
 series_first=inv(0)==1 and inv(1)==-F(1,6) and zeta(1)==F(1,3),
 diag_degree=(N,I)==(30,10) and N-I>=I+4,
 front_main=(q['N'],q['I'])==(N,I) and (p['N'],p['I'])==(N+2,I+2),
 common=q['h']==p['h']==h0 and q['cut']==p['cut']==5,
 diag=q['N']-q['I']==p['N']-p['I'] and p['I']==I+2,
 zero_mode=len(q['diag'])==I//2+1 and len(p['diag'])==I//2+2,
 shared=len(Q['grant'])==6 and all(a==j and 2*a+l==N-I and l>=2 and 0<tau*v<=u and 0<k<=g for j,(a,l,u,v,g,k) in enumerate(Q['grant'])),
 ratio_pi=0<tau*(1+I//2)<=9,
 matched=tau==VQ*N*(N+1)*h0*h0,
 grant=0<2*sum(z[-1] for z in Q['grant'])==Q['save'],
 joined=0<u==q['fee']+VQ*p['fee']-Q['save'],
 floor=F0['N']==2*fl and F0['I']==fl and F0['h']==2*h0,
 floor_cost=0<(1+VQ)*floor<W0/500,
 weight=W0==W1 and 0<W0<1 and x==y and x==A['weight'],
 switch=0<r<=req<B,parts=u+floor*(1+VQ)==r*W0,
 swap=1<T0==T1<tr and T0*W0==F(101,100)*(betaC(N,I)*D**I+VQ*betaC(N+2,I+2)*D**(I+2)),
 role=S['N']==n and S['I']==i and S['h']==h and S['cut']==cut,
 intervals=2*bins==2048 and h0==h-D and D/(2*bins)>0,
 transport=W0==W1 and E[0]==E0[0]==1 and len(E0)==len(E)==n+1,
 moments=all(0<a<=v<=(h+D/(2*bins))**j for j,(a,v) in enumerate(zip(E0,E))),
 positive=min(S['vec'])>=0 and len(S['vec'])==n+1,
 endpoint=raw==sum(a*h**l for l,a in enumerate(S['vec'])),
 reverse_pair=0<exact<e<=ef<F(1,4) and e-exact<F(1,500),
 odd_tr=O['k']==k and O['tr']==tr and O['cube']['I']==k and O['cube']['N']==3*k,
 odd_h=O['cube']['tri'] and O['cube']['h']==h0,
 odd_z=O['z']==z and O['den']==6*F(factorial(3*k-1),factorial(k-1)**3)*(z*z*(1-2*z))**k>0,
 odd=0<O['cube']['fee']*tr==ot*O['den'] and ot<=odd_fee<F(1,10000),
 odd_both=2*C*odd_fee<=two<F(1,256),mark_level=F(M['z'])==z and F(M['D'])==L,
 mark_order=M['N']==n and M['i']==i and M['w']==w,mark_beta=M['c']==w*i*comb(n-1,i),
 sieve=M['H']==2048 and len(M['hist'])==M['I']==12 and M['R']==36 and M['panels']==4096,
 delay=M['delay']['step']==4096 and M['delay']['der']<=32768 and 3172*M['B']<1000*M['delay']['Gend']<3173*M['B'],
 smin=(L-F(1,2))/z>3,smax=L/z<M['R'],
 lower=F(M['L'])-F(M['cost'])>=net>F(14,5),
 beta=beta>=w*(B+ef),combine=total>=2*C*beta+two and total<F(27,10),
 outer=0<1-ratio<=1-r/B,local=0<margin<=net-total)
 assert all(flags.values()),[k for k,v in flags.items() if not v]
 book=dict(version='G217',status='private K9 finite candidate only. Actual G081 sources, common Fourier signs on measured head, EH transport, limits and full Lean open.',
  K=K,theta=1-F(1,2**K),ell=ell,t=t,f=f,b=b,h0=h0,h=h,Cb=Cb,D=D,d=d,level=L,z=z,N=n,i=i,w=w,R=R,cap=cap,
  front_N=N,front_I=I,tau=tau,v=VQ,bins=bins,diag_saved=down(Q['save']/W0,108),req=req,B=B,outer_ratio=ratio,outer_margin=1-ratio,transfer=tr,e=ef,beta=beta,odd=odd_fee,odd_both=two,total=total,left=net,local_margin=margin,guards=flags,evidence=ids)
 sha=dump('G217_ledger',book)
 print('G217 K9',len(flags),'guards',len(ids),'hashes SHA256',sha)
 print('req',float(req),'B',float(B),'e',float(ef),'tr',float(T0),'odd2',float(two))
 print('Dsave',float(book['diag_saved']),'no_width',float(raw),'finite_bin_penalty',float(e-exact))
 print('outer margin',float(1-ratio),'L',float(net),'U',float(total),'strict margin',float(margin),margin)
 print('terms',sum(len(s['table']) for s in sets),sum(len(o['rows']) for o in rest),'powers',len(P['axis']))
betaC=beta
if __name__=='__main__':build()

