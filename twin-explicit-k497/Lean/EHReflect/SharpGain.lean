import EHReflect.SharpTurn

/-! An unscaled gain cost of 378, including the global first and second derivatives. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Short Finset Set
open scoped ContDiff

open Four

theorem gain_d (x : ℝ) : HasDerivAt gain (deriv turn (2*x)-deriv turn x) x := by
  have hi := (contDiff_infty_iff_deriv.mp turn_smooth).1
  have hu : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2:ℝ)
  have ha := ((((hi (2*x)).hasDerivAt.comp x hu).div_const 2).sub (hi x).hasDerivAt)
  convert ha using 1
  ring

theorem gain_dd (x : ℝ) :
    HasDerivAt (deriv gain) (2*deriv (deriv turn) (2*x) - deriv (deriv turn) x) x := by
  rw [show deriv gain = (fun x => deriv turn (2*x)-deriv turn x) from
    funext fun t => (gain_d t).deriv]
  have hi := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp turn_smooth).2).1
  have hu : HasDerivAt (fun t : ℝ => 2*t) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2:ℝ)
  have ha := ((hi (2*x)).hasDerivAt.comp x hu).sub (hi x).hasDerivAt
  convert ha using 1
  ring

theorem turn_abs (x : ℝ) : |turn x| ≤ |x| := by
  rw [turn,abs_mul,abs_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.smoothTransition.le_one _)

theorem gain_bound (x : ℝ) : |gain x| ≤ 378 := by
  rcases le_or_gt (1/4:ℝ) x with hx|hx
  · rcases le_or_gt x (3/2) with hy|hy
    · have hp : 0 ≤ x := by linarith
      rw [gain]
      apply (abs_sub _ _).trans
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      apply (add_le_add (div_le_div_of_nonneg_right (turn_abs _) (by norm_num : (0:ℝ) ≤ 2))
        (turn_abs _)).trans
      rw [abs_of_nonneg (show 0 ≤ 2*x by positivity),abs_of_nonneg hp]
      linarith
    rw [gain_right x hy,abs_zero];norm_num
  rw [gain_left x hx,abs_zero];norm_num

theorem gain_cost : GainCost 378 := by
  refine ⟨by norm_num,fun x => ⟨gain_bound x,?_,?_⟩⟩
  · rw [(gain_d x).deriv]
    exact (abs_sub _ _).trans ((add_le_add (turn_bounds _).1 (turn_bounds _).1).trans
      (by norm_num))
  · rw [(gain_dd x).deriv]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (turn_bounds _).2 (by norm_num : (0:ℝ) ≤ 2))
      (turn_bounds _).2).trans (by norm_num)

#print axioms gain_d
#print axioms gain_dd
#print axioms gain_cost
end EHReflect.Resolution.Sharp
