from pathlib import Path
src=Path('tilt_fractional_tight.py').read_text()
exec(src[:src.index('for L in [17,19]:')])
def proj(L,R,al,be,E,D):
 base,rk=projbase(L,al)
 if R==0:return base*I(1,be,E,D)+F(rk,2)*I(2,be,E,D)
 return min((base+rk*R)*I(a,be,E,D)/a**R for a in range(2,len(D)+1))
L=17;R=32;alpha=beta=F(1,2)
Bhi=proj(L,R,alpha,beta,B_E,B_D);Slo=proj(L,0,beta,alpha,S_E,S_D)
Shi=proj(L,R,alpha,beta,S_E,S_D);Blo=proj(L,0,beta,alpha,B_E,B_D)
val=8*2*(sq_up(Bhi*Slo)+sq_up(Shi*Blo))
assert val<F(1,4)
print('high A8 Amp24 exact ratio',float(4*val),'strict')
