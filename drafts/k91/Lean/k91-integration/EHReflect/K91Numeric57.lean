import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
def toll57 : ℚ := 25/12*11/4*57/(999/1000)
def RUpper57 : ℚ := 17/2*toll57*((5/10^13)/b+32/10^11)+2/2^80
def ErrUpper57 : ℚ := 8/10^15
def payUpper57 : ℚ := 3/2*LUpper+ErrUpper57+face+tiny
theorem dLarge_78 : 1/2^78≤dLarge := by decide +kernel
theorem reference_upper57 : RUpper57≤382 := by decide +kernel
theorem error_sq_upper57 : 9*8*382*JUpper<ErrUpper57^2 := by decide +kernel
theorem final_bill_strict57 : payUpper57<target := by decide +kernel
theorem final_bill_real57 {L J R E2 C0 C1 : ℝ}
    (hL : L≤(LUpper:ℝ)) (hJ : J≤(JUpper:ℝ)) (hR : 0≤R) (hJ0 : 0≤J)
    (hE2 : E2≤5334) (hC0 : C0≤5/10^13) (hC1 : C1≤32/10^11)
    (hRef : R≤(17:ℝ)/2*(toll57:ℝ)*(C0/(b:ℝ)+C1)+2/2^80) :
    (3:ℝ)/2*L+3*Real.sqrt (8*R*J)+(face:ℝ)+(70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3 <(target:ℝ) := by
  have hR' : R≤382 := by
    have hb : 0<(b:ℝ) := by norm_num [b]
    have ht : 0≤(17:ℝ)/2*(toll57:ℝ) := by norm_num [toll57]
    have he := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hC0 hb.le) hC1) ht
    have hr : (17:ℝ)/2*(toll57:ℝ)*((5/10^13)/(b:ℝ)+32/10^11)+2/2^80≤382 := by norm_num [toll57,b]
    linarith only [hRef,he,hr]
  have hm : 8*R*J≤8*382*(JUpper:ℝ) := by gcongr
  have hs : 3*Real.sqrt (8*R*J)≤(ErrUpper57:ℝ) := by
    apply nonneg_le_nonneg_of_sq_le_sq (by norm_num [ErrUpper57])
    rw [←pow_two,←pow_two]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have hh : (9:ℝ)*8*382*(JUpper:ℝ)≤(ErrUpper57:ℝ)^2 := by norm_num [JUpper,ErrUpper57]
    nlinarith only [hm,hh]
  have htiny : (70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3≤(tiny:ℝ) := by
    unfold tiny
    push_cast
    gcongr <;> norm_num [b,d,tau]
  have hpay : (payUpper57:ℝ)<(target:ℝ) := by exact_mod_cast final_bill_strict57
  have he : ((payUpper57:ℚ):ℝ)=(3:ℝ)/2*(LUpper:ℝ)+(ErrUpper57:ℝ)+(face:ℝ)+(tiny:ℝ) := by unfold payUpper57;push_cast;ring
  rw [he] at hpay
  linarith only [hL,hs,htiny,hpay]
#print axioms final_bill_real57
end EHReflect.Resolution.K91
