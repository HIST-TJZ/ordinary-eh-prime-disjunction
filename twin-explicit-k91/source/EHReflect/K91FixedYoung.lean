import EHReflect.K91Numeric57
noncomputable section
namespace EHReflect.Resolution.K91
set_option maxHeartbeats 0
def W : ℚ := 2^59
def fixedYoung45 : ℚ := 3*W*JUpper+6*RUpper/W
def fixedYoung57 : ℚ := 3*W*JUpper+6*RUpper57/W
theorem W_pos : 0<W := by decide +kernel
theorem fixedYoung45_upper : fixedYoung45≤ErrUpper := by decide +kernel
theorem fixedYoung57_upper : fixedYoung57≤ErrUpper57 := by decide +kernel
theorem fixedYoung45_real {J R : ℝ} (hJ : J≤(JUpper:ℝ)) (hR : R≤(RUpper:ℝ)) :
    3*(W:ℝ)*J+6*R/(W:ℝ)≤(ErrUpper:ℝ) := by
  have h : (fixedYoung45:ℝ)≤(ErrUpper:ℝ) := by exact_mod_cast fixedYoung45_upper
  unfold fixedYoung45 at h
  push_cast at h
  exact (add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num [W]))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (by norm_num [W]))).trans h
theorem fixedYoung57_real {J R : ℝ} (hJ : J≤(JUpper:ℝ)) (hR : R≤(RUpper57:ℝ)) :
    3*(W:ℝ)*J+6*R/(W:ℝ)≤(ErrUpper57:ℝ) := by
  have h : (fixedYoung57:ℝ)≤(ErrUpper57:ℝ) := by exact_mod_cast fixedYoung57_upper
  unfold fixedYoung57 at h
  push_cast at h
  exact (add_le_add (mul_le_mul_of_nonneg_left hJ (by norm_num [W]))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num)) (by norm_num [W]))).trans h
theorem final_fixed_bill57 {L J R E2 C0 C1 : ℝ}
    (hL : L≤(LUpper:ℝ)) (hJ : J≤(JUpper:ℝ))
    (hE2 : E2≤5334) (hC0 : C0≤5/10^13) (hC1 : C1≤32/10^11)
    (hRef : R≤(17:ℝ)/2*(toll57:ℝ)*(C0/(b:ℝ)+C1)+2/2^80) :
    (3:ℝ)/2*L+3*(W:ℝ)*J+6*R/(W:ℝ)+(face:ℝ)+(70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3 <(target:ℝ) := by
  have hR : R≤(RUpper57:ℝ) := by
    have hb : 0<(b:ℝ) := by norm_num [b]
    have ht : 0≤(17:ℝ)/2*(toll57:ℝ) := by norm_num [toll57]
    have he := mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right hC0 hb.le) hC1) ht
    have hm : (RUpper57:ℝ)=(17:ℝ)/2*(toll57:ℝ)*((5/10^13)/(b:ℝ)+32/10^11)+2/2^80 := by norm_num [RUpper57,toll57,b]
    rw [hm]
    linarith only [hRef,he]
  have hs := fixedYoung57_real hJ hR
  have htiny : (70:ℝ)/15*E2*(d:ℝ)*(tau:ℝ)^2/(b:ℝ)^3≤(tiny:ℝ) := by
    unfold tiny
    push_cast
    gcongr <;> norm_num [b,d,tau]
  have hpay : (payUpper57:ℝ)<(target:ℝ) := by exact_mod_cast final_bill_strict57
  have he : ((payUpper57:ℚ):ℝ)=(3:ℝ)/2*(LUpper:ℝ)+(ErrUpper57:ℝ)+(face:ℝ)+(tiny:ℝ) := by unfold payUpper57;push_cast;ring
  rw [he] at hpay
  linarith only [hL,hs,htiny,hpay]
#print axioms fixedYoung45_real
#print axioms fixedYoung57_real
#print axioms final_fixed_bill57
end EHReflect.Resolution.K91
