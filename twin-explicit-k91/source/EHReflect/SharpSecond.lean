import EHReflect.SharpGlue

/-! Differentiate the quotient identity twice without introducing high powers of the inverse denominator. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

def den (x : ℝ) := expNegInvGlue x+expNegInvGlue (1-x)
def alt (x : ℝ) := atom 2 x-atom 2 (1-x)
def both (x : ℝ) := curvature x+curvature (1-x)

theorem den_pos (x : ℝ) : 0 < den x := Real.smoothTransition.pos_denom x

theorem den_deriv (x : ℝ) : HasDerivAt den (alt x) x := by
  simpa only [den,alt,sub_eq_add_neg] using (glue x).add (reflected x)

theorem alt_deriv (x : ℝ) : HasDerivAt alt (both x) x := by
  have hh := (glue_second (1-x)).comp x ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  simpa only [alt,both,Function.comp_def,zero_sub,mul_neg,mul_one,sub_neg_eq_add] using
    (glue_second x).sub hh

theorem first_id :
    (fun x => deriv Real.smoothTransition x*den x+Real.smoothTransition x*alt x) = atom 2 := by
  have h : (fun x => Real.smoothTransition x*den x) = expNegInvGlue := by
    funext x
    exact div_mul_cancel₀ _ (den_pos x).ne'
  funext x
  have he := ((transition 1).next.1 x).mul (den_deriv x)
  rw [h] at he
  exact he.unique (glue x)

theorem second_id (x : ℝ) :
    deriv (deriv Real.smoothTransition) x*den x =
      (1-Real.smoothTransition x)*curvature x-
      Real.smoothTransition x*curvature (1-x) - 2*deriv Real.smoothTransition x*alt x := by
  have ht := (transition 2).next
  have he := ((ht.2.next.1 x).mul (den_deriv x)).add ((ht.1 x).mul (alt_deriv x))
  rw [first_id] at he
  have hu := he.unique (glue_second x)
  rw [both] at hu
  linarith only [hu]

theorem alt_bound (x : ℝ) : |alt x| ≤ 1 := by
  obtain ⟨hp,hp'⟩ := glue_slope x
  obtain ⟨hq,hq'⟩ := glue_slope (1-x)
  unfold alt
  exact abs_le.mpr ⟨by linarith only [hp,hq'],by linarith only [hp',hq]⟩

theorem second_bound (x : ℝ) : |deriv (deriv Real.smoothTransition) x| ≤ 81 := by
  have ht := Real.smoothTransition.nonneg x
  have ht' := sub_nonneg.mpr (Real.smoothTransition.le_one x)
  have hh : |deriv (deriv Real.smoothTransition) x*den x| ≤ 9 := by
    rw [second_id]
    apply (abs_sub _ _).trans
    apply (add_le_add (abs_sub _ _) (le_refl _)).trans
    rw [abs_mul,abs_mul,abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg ht,
      abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    have h := mul_le_mul (slope x) (alt_bound x) (abs_nonneg _) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left (glue_curve x) ht',
      mul_le_mul_of_nonneg_left (glue_curve (1-x)) ht,h]
  have hi : |(den x)⁻¹| ≤ 9 := glue_denom x
  rw [← mul_inv_cancel_right₀ (den_pos x).ne' (deriv (deriv Real.smoothTransition) x)]
  rw [abs_mul]
  exact (mul_le_mul hh hi (abs_nonneg _) (by norm_num)).trans (by norm_num)

#print axioms first_id
#print axioms second_id
#print axioms alt_bound
#print axioms second_bound
end EHReflect.Resolution.Sharp
