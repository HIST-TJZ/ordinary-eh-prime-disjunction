import EHReflect.BalanceConclusion

/-! An exact bound on the slope of the smooth transition, including both endpoints. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

theorem exp_sym (t : ℝ) : 2+t^2 ≤ Real.exp t + Real.exp (-t) := by
  have h : (t/2)^2 ≤ Real.sinh (t/2)^2 := by
    rcases le_total 0 (t/2) with h|h
    · exact pow_le_pow_left₀ h (Real.self_le_sinh_iff.mpr h) 2
    · have he := Real.sinh_le_self_iff.mpr h
      simpa only [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg he) 2
  have hh := Real.cosh_two_mul (t/2)
  rw [mul_div_cancel₀ t (by norm_num : (2:ℝ) ≠ 0),Real.cosh_eq,Real.cosh_sq'] at hh
  linarith only [h,hh]

theorem exp_ratio (p q : ℝ) :
    (4+(p-q)^2)*Real.exp (-p)*Real.exp (-q) ≤ (Real.exp (-p)+Real.exp (-q))^2 := by
  have h := exp_sym (p-q)
  rw [show p-q = -q-(-p) by ring,neg_sub,Real.exp_sub,Real.exp_sub] at h
  have a := Real.exp_pos (-p)
  have b := Real.exp_pos (-q)
  field_simp at h
  rw [le_div_iff₀ (mul_pos a b)] at h
  linarith only [h]

theorem rational {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x+y=1) :
    (x⁻¹)^2+(y⁻¹)^2 ≤ 2*(4+(x⁻¹-y⁻¹)^2) := by
  field_simp
  rw [mul_pow,div_le_div_iff_of_pos_right (by positivity)]
  have hq : y=1-x := by linarith only [h]
  rw [hq]
  have hn : 0 ≤ (2*x-1)^2 * (2*(x-1/2)^2 + 1/2) := by positivity
  linarith only [hn]

theorem glue (x : ℝ) : HasDerivAt expNegInvGlue (atom 2 x) x := by
  simpa only [atom_zero,Nat.cast_zero,mul_zero,sub_zero] using atom_deriv 0 x

theorem reflected (x : ℝ) :
    HasDerivAt (fun t => expNegInvGlue (1-t)) (-atom 2 (1-x)) x := by
  have h := (glue (1-x)).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  simpa only [Function.comp_def,zero_sub,mul_neg,mul_one] using h

theorem formula (x : ℝ) :
    deriv Real.smoothTransition x =
      ((x⁻¹)^2+((1-x)⁻¹)^2)*expNegInvGlue x*expNegInvGlue (1-x) /
      (expNegInvGlue x+expNegInvGlue (1-x))^2 := by
  have h := ((glue x).div ((glue x).add (reflected x)) (Real.smoothTransition.pos_denom x).ne').deriv
  rw [show Real.smoothTransition = (fun t => expNegInvGlue t /
    (expNegInvGlue t+expNegInvGlue (1-t))) from rfl,h]
  unfold atom
  ring

theorem monotone_slope (x : ℝ) : 0 ≤ deriv Real.smoothTransition x := by
  rw [formula]
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _))
    (expNegInvGlue.nonneg _)) (sq_nonneg _)

theorem slope (x : ℝ) : |deriv Real.smoothTransition x| ≤ 2 := by
  rw [abs_of_nonneg (monotone_slope x),formula]
  rcases le_or_gt x 0 with hx|hx
  · rw [expNegInvGlue.zero_of_nonpos hx,mul_zero,zero_mul,zero_div];norm_num
  rcases le_or_gt (1-x) 0 with hy|hy
  · rw [expNegInvGlue.zero_of_nonpos hy,mul_zero,zero_div];norm_num
  apply (div_le_iff₀ (pow_pos (Real.smoothTransition.pos_denom x) 2)).mpr
  have hh := rational hx hy (by ring)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (expNegInvGlue.nonneg _)) (expNegInvGlue.nonneg _)).trans ?_
  rw [expNegInvGlue,expNegInvGlue,if_neg (not_le.mpr hx),if_neg (not_le.mpr hy)]
  linarith only [exp_ratio x⁻¹ (1-x)⁻¹]

#print axioms exp_sym
#print axioms exp_ratio
#print axioms rational
#print axioms formula
#print axioms monotone_slope
#print axioms slope
end EHReflect.Resolution.Sharp
