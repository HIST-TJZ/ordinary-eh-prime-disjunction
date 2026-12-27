import Mathlib
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def K : ℕ := 91
def b : ℚ := 1/2^38
def d : ℚ := 1/2^39
def t : ℚ := 1/2^95
def tau : ℚ := 1/2^70
def f : ℚ := 1001/(1000*((2:ℚ)^91-3))
def delta : ℚ := 513*92*42100*f^2
def A : ℚ := 67
def Af : ℚ := 27/2
def Bbar : ℚ := 46866789431/1099511627776
def hEff : ℚ := 49645
def Ncap : ℚ := 135
def s : ℚ := b+2*d
def rho : ℚ := 3/3250
def cap (m N : ℚ) (s c H lnH : ℚ) := max (2*c*H) (c*H+2*c^2*(1+(7/10)*m-lnH))+4*H^3*N*s
def I : ℚ := 3*hEff*A*s^2/b*cap 39 Ncap s ((201/100*b+2*d)/s) 16 (27/10)
def E : ℚ := 256/253*640000*A*b*(2+38)
def target : ℚ := (Bbar-I-E)*d*(1-3*d)/2
def dLarge : ℚ := min (d/2) (t/(8*d))
def dSmall : ℚ := tau/400
def heat : ℚ := 45
def toll : ℚ := 25/12*11/4*heat/(999/1000)
def RUpper : ℚ := 17/2*toll*((5/10^13)/b+32/10^11)+2/2^80
def LUpper : ℚ := 43/10^18
def JUpper : ℚ := 201/10^35
def ErrUpper : ℚ := 7/10^15
def face : ℚ := 3*A*t/b/(1-2*d)
def tiny : ℚ := 70/15*5334*d*tau^2/b^3
def payUpper : ℚ := 3/2*LUpper+ErrUpper+face+tiny
def Dodd : ℚ := 3*Af*f*(cap 91 0 f 3 26 3*82346+4*26^3*f*10965896)
def focus2 : ℚ := 32^2*4/rho*(65/4)*Dodd

theorem target_pos : 0<target := by decide +kernel
theorem widths : f≤tau/400 ∧ tau≤b ∧ f≤d ∧ dSmall≤dLarge ∧ f≤dSmall ∧
    f≤(1:ℚ)/2^35/100 ∧ b≤1/2^35 ∧ 2*d<1/2^35 := by decide +kernel
theorem mask_large : (1-201/100*d)/2>49/100 := by decide +kernel
theorem rank_guard : d≤rho/200 ∧ 50*(b+2*d)*2167<1 := by decide +kernel
theorem pure_grade_guard : 5/(2*d)+7+3*(91+40)+4 <1/(50*f) := by decide +kernel
theorem source_index_guard : (2^91-3:ℕ)+2<2^91 := by decide
theorem reference_upper : RUpper≤302 := by decide +kernel
theorem error_sq_upper : 9*8*302*JUpper<ErrUpper^2 := by decide +kernel
theorem final_bill_strict : payUpper<target := by decide +kernel
theorem opposite_strict : focus2<1/256 := by decide +kernel

theorem final_bill_real {L J R E2 C0 C1 : ℝ}
    (hL : L≤(LUpper:ℝ)) (hJ : J≤(JUpper:ℝ)) (hR : 0≤R) (hJ0 : 0≤J)
    (hE2 : E2≤5334) (hC0 : C0≤5/10^13) (hC1 : C1≤32/10^11)
    (hRef : R≤(17:ℝ)/2*(toll:ℝ)*(C0/(b:ℝ)+C1)+2/2^80) :
    (3:ℝ)/2*L+3*Real.sqrt (8*R*J)+(face:ℝ)+(70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3 <(target:ℝ) := by
  have hR' : R≤302 := by
    have hb : 0<(b:ℝ) := by norm_num [b]
    have ht : 0≤(17:ℝ)/2*(toll:ℝ) := by norm_num [toll,heat]
    have he := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hC0 hb.le) hC1) ht
    have hr : (17:ℝ)/2*(toll:ℝ)*((5/10^13)/(b:ℝ)+32/10^11)+2/2^80≤302 := by norm_num [toll,heat,b]
    linarith only [hRef,he,hr]
  have hm : 8*R*J≤8*302*(JUpper:ℝ) := by gcongr
  have hs : 3*Real.sqrt (8*R*J)≤(ErrUpper:ℝ) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num [ErrUpper])
    rw [←pow_two,←pow_two]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh : (9:ℝ)*8*302*(JUpper:ℝ)≤(ErrUpper:ℝ)^2 := by norm_num [JUpper,ErrUpper]
    nlinarith only [hm,hh]
  have htiny : (70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3≤(tiny:ℝ) := by
    unfold tiny
    push_cast
    gcongr <;> norm_num [b,d,tau]
  have hpay : (payUpper:ℝ)<(target:ℝ) := by exact_mod_cast final_bill_strict
  have he : ((payUpper:ℚ):ℝ)=(3:ℝ)/2*(LUpper:ℝ)+(ErrUpper:ℝ)+(face:ℝ)+(tiny:ℝ) := by unfold payUpper;push_cast;ring
  rw [he] at hpay
  linarith only [hL,hs,htiny,hpay]

#print axioms final_bill_strict
#print axioms final_bill_real
#print axioms opposite_strict
end EHReflect.Resolution.K91
