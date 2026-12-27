import Mathlib
namespace EHReflect.Resolution.K224
-- Frozen arithmetic certificate only. Analytic transport is a separate obligation.
def K : ℕ := 224
def n : ℕ := 2^K-3
def f : ℚ := 1001 / (1000*(n:ℚ))
def dy (k : ℕ) : ℚ := 1/(2:ℚ)^k
def A : ℚ := 27/2
def b : ℚ := dy 53
def d : ℚ := dy 55
def t : ℚ := dy 129
def rho : ℚ := dy 17
def N : ℚ := 2080
def s : ℚ := b+2*d
def hf : ℚ := 3*f
def hd : ℚ := (201/100)*b
def hr : ℚ := hd+2*d
def Lr : ℚ := 37/10
def v : ℚ := 16/100
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem fine_stride : 1/((1-1/1001:ℚ)*f)=(n:ℚ) ∧ n+2<2^K := by decide +kernel
theorem room_width : f<b/100 ∧ f<t/400 ∧ f<rho/40000 ∧ 2*d<rho/400 ∧ 50*s*32<1 ∧ d<1/256 ∧ 16*s<1 ∧ 26*f<1 := by decide +kernel
theorem cutoff_room : (2*Lr+v+1)*hf<26*f ∧ (2*Lr+v+1)*hd<18*b ∧ (2*Lr+v+1)*hr<16*s ∧ (136/10:ℚ)<16 := by decide +kernel

def cap (m N s c H lnH : ℚ) : ℚ :=
  max (2*c*H) (c*H+2*c*c*(1+7/10*m-lnH))+4*H^3*N*s
def I0 : ℚ := 3*N*N*A*s*s/b*cap 55 N s (hr/s) 16 (27/10)
def I : ℚ := 384*I0
def E : ℚ := (256/253)*640000*A*b*(2+53)
def main : ℚ := 51/10000
def window : ℚ := d*(1-3*d)
def target : ℚ := (main-I-E)*window/2
def P : ℚ := (8/5+5536/5*b)*4297+16*b*59671
def mass : ℚ := 7/10*(78-1)+1
def k : ℚ := 57
def dl : ℚ := min (d/2) (t/(8*d))
def ds : ℚ := t/400
def toll : ℚ := 25/12*(11/4)*k/(999/1000)
def c4 : ℚ := P*(17/2)*toll/b+2
def face : ℚ := 3*A*t/b/(1-2*d)
def tiny : ℚ := 70*d*t*t/b^3
def odd : ℚ := A*f*(15*cap 224 6 f 3 26 3+20*(9+4*26^3*6*f))/120
def left : ℚ := target-face-tiny
def W : ℚ := left/(2*odd)
def pay : ℚ := face+tiny+2*c4/W+W*odd
theorem mass_and_width : dl≥ds ∧ dl≥dy 78 ∧ (1000*k)/(1000*k-1)*mass/k<1 := by decide +kernel
theorem target_positive : 0<target ∧ 0<left ∧ 0<odd ∧ 0<W := by decide +kernel
theorem quadratic_margin : 8*c4*odd<left^2 := by decide +kernel
theorem pay_margin : pay<target ∧ I+E+2*pay/window < main := by decide +kernel
#print axioms fine_stride
#print axioms room_width
#print axioms cutoff_room
#print axioms mass_and_width
#print axioms target_positive
#print axioms quadratic_margin
#print axioms pay_margin
end EHReflect.Resolution.K224
