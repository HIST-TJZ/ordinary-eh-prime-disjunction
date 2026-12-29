import EHReflect.SharpSlope

/-! Exponential tangent bounds for the first two derivatives of the elementary glue. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

theorem tangent (t : ℝ) : t ≤ Real.exp (t-1) := by
  linarith only [Real.add_one_le_exp (t-1)]

theorem exp_small : Real.exp (-1) ≤ 10/27 := by
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  linarith only [Real.exp_one_gt_d9]

theorem tangent_two {u : ℝ} (hu : 0 ≤ u) : u^2*Real.exp (-u) ≤ 1 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ u/2) (tangent (u/2)) 2
  calc
    _ ≤ 4 * (Real.exp (u/2-1))^2 * Real.exp (-u) := by
      have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
      linarith only [h₁]
    _ = 4 * (Real.exp (-1))^2 := by
      rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ ≤ 1 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_small 2)
      (by norm_num : (0:ℝ) ≤ 4)).trans (by norm_num)

theorem tangent_four {u : ℝ} (hu : 0 ≤ u) : u^4*Real.exp (-u) ≤ 5 := by
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ u/4) (tangent (u/4)) 4
  calc
    _ ≤ 256 * (Real.exp (u/4-1))^4 * Real.exp (-u) := by
      have h₁ := mul_le_mul_of_nonneg_right h (Real.exp_pos (-u)).le
      linarith only [h₁]
    _ = 256 * (Real.exp (-1))^4 := by
      rw [mul_assoc,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul]
      push_cast
      ring_nf
    _ ≤ 5 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le exp_small 4)
      (by norm_num : (0:ℝ) ≤ 256)).trans (by norm_num)

def curvature (x : ℝ) := atom 4 x - atom 3 x*2

theorem glue_slope (x : ℝ) : 0 ≤ atom 2 x ∧ atom 2 x ≤ 1 := by
  refine ⟨mul_nonneg (sq_nonneg _) (expNegInvGlue.nonneg _),?_⟩
  rcases le_or_gt x 0 with hx|hx
  · rw [atom,expNegInvGlue.zero_of_nonpos hx,mul_zero];norm_num
  rw [atom,expNegInvGlue,if_neg (not_le.mpr hx)]
  exact tangent_two (by positivity)

theorem glue_curve (x : ℝ) : |curvature x| ≤ 5 := by
  rcases le_or_gt x 0 with hx|hx
  · simp only [curvature,atom,expNegInvGlue.zero_of_nonpos hx,mul_zero,zero_mul,
      sub_zero,abs_zero];norm_num
  have h₀ : 0 < x⁻¹ := by positivity
  have ha := (glue_slope x).2
  have hn : -atom 2 x ≤ curvature x := by
    have h := mul_nonneg (mul_nonneg (sq_nonneg (x⁻¹-1)) (sq_nonneg x⁻¹))
      (expNegInvGlue.nonneg x)
    unfold curvature atom
    linarith only [h]
  apply abs_le.mpr
  refine ⟨by linarith only [ha,hn],?_⟩
  refine (sub_le_self _ (mul_nonneg (mul_nonneg (pow_nonneg h₀.le 3)
    (expNegInvGlue.nonneg x)) (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  rw [atom,expNegInvGlue,if_neg (not_le.mpr hx)]
  exact tangent_four h₀.le

theorem glue_second (x : ℝ) : HasDerivAt (atom 2) (curvature x) x := by
  simpa only [curvature,Nat.cast_ofNat] using atom_deriv 2 x

#print axioms glue_slope
#print axioms glue_curve
#print axioms glue_second
end EHReflect.Resolution.Sharp
