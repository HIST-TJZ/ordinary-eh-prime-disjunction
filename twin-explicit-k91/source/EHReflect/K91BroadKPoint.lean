import EHReflect.K91BroadBounds
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
theorem broadKPrime_lo91 {t : ℝ} (ht : 0≤t) (hl : t≤broadLo91) :
    |deriv broadK91 t|≤65*broadE091/broadLo91^5*t^5 := by
  rw [broadK_deriv91,broadTail_one91 hl]
  have hc := broadC6_nn91 ht
  have hp : 0≤6*broadC691 t*t^5 := by positivity
  simp only [sub_self,mul_zero,zero_mul,zero_sub,abs_neg,abs_of_nonneg hp]
  have H := mul_le_mul_of_nonneg_right (broadC6_bound91 ht) (show 0≤6*t^5 by positivity)
  rw [broadTail_one91 hl,mul_one] at H
  convert H using 1 <;> ring

theorem broadKDouble_lo91 {t : ℝ} (ht : 0≤t) (hl : t≤broadLo91) :
    |deriv (deriv broadK91) t|≤325*broadE091/broadLo91^5*t^4 := by
  rw [broadK_deriv291,broadTail_one91 hl]
  have hc := broadC6_nn91 ht
  have hp : 0≤30*broadC691 t*t^4 := by positivity
  simp only [sub_self,mul_zero,zero_mul,zero_sub,abs_neg,abs_of_nonneg hp]
  have H := mul_le_mul_of_nonneg_right (broadC6_bound91 ht) (show 0≤30*t^4 by positivity)
  rw [broadTail_one91 hl,mul_one] at H
  convert H using 1 <;> ring

theorem broadKPrime_mid91 {t : ℝ} (hl : broadLo91≤t) :
    |deriv broadK91 t|≤65*broadE091 := by
  have ht := broadRange91.1.trans_le hl
  have hc := broadC6_nn91 ht.le
  have hW := broadTail_range91 t
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  have hE := broadG_le91 hl
  have hP := broadPrime_bound91 ht.le
  have h0 : 0≤65*(1-broadTail91 t)*broadG91 t := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hW.2)) hG
  have h1 : 0≤6*broadC691 t*t^5 := by positivity
  rw [broadK_deriv91,abs_of_nonpos (by linarith only [h0,h1])]
  unfold broadPrime91 at hP
  have hC := broadC6_point91 ht
  have H := mul_le_mul_of_nonneg_left hC (show 0≤6*t^5 by positivity)
  have he : 6*t^5*(((65/6)*broadG91 t/t^5)*broadTail91 t)=65*broadTail91 t*broadG91 t := by field_simp [ht.ne'];ring
  rw [he] at H
  nlinarith only [H,hE]

theorem broadKDouble_mid91 {t : ℝ} (hl : broadLo91≤t) :
    |deriv (deriv broadK91) t|≤4700*broadE091 := by
  have ht := broadRange91.1.trans_le hl
  have hc := broadC6_nn91 ht.le
  have hW := broadTail_range91 t
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  have hE := broadG_le91 hl
  have h0 : 0≤65^2*(1-broadTail91 t)*broadG91 t := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hW.2)) hG
  have h1 : 0≤30*broadC691 t*t^4 := by positivity
  have h2 : 65^2*(1-broadTail91 t)*broadG91 t≤4700*broadE091 := by
    have H := mul_le_mul_of_nonneg_right (show 1-broadTail91 t≤1 by linarith only [hW.1]) hG
    have hEN : 0≤broadE091 := by norm_num [broadE091]
    nlinarith only [H,hE,hEN]
  have hC := broadC6_point91 ht
  have H := mul_le_mul_of_nonneg_left hC (show 0≤30*t^5 by positivity)
  have he : 30*t^5*(((65/6)*broadG91 t/t^5)*broadTail91 t)=325*broadTail91 t*broadG91 t := by field_simp [ht.ne'];ring
  rw [he] at H
  have h3 : 30*broadC691 t*t^4≤4700*broadE091 := by
    have hT := mul_le_mul_of_nonneg_right hW.2 hG
    have hL : 325≤4700*broadLo91 := by norm_num [broadLo91]
    have hEN : 0≤broadE091 := by norm_num [broadE091]
    have hA := mul_le_mul_of_nonneg_right (hL.trans (mul_le_mul_of_nonneg_left hl (by norm_num))) hEN
    have hB : (30*broadC691 t*t^4)*t≤(4700*broadE091)*t := by
      nlinarith only [H,hT,hE,hA]
    by_contra! hbad
    exact (not_lt_of_ge hB) (mul_lt_mul_of_pos_right hbad ht)
  rw [broadK_deriv291,abs_le]
  constructor <;> linarith only [h0,h1,h2,h3]

theorem broadKPrime_hi91 {t : ℝ} (ht : broadHi91≤t) :
    deriv broadK91 t= -65*broadG91 t := by
  rw [broadK_deriv91,broadTail_zero91 ht,broadC6_zero91 ht]
  ring

theorem broadKDouble_hi91 {t : ℝ} (ht : broadHi91≤t) :
    deriv (deriv broadK91) t=65^2*broadG91 t := by
  rw [broadK_deriv291,broadTail_zero91 ht,broadC6_zero91 ht]
  ring
#print axioms broadKPrime_mid91
#print axioms broadKDouble_mid91
end EHReflect
