import EHReflect.TripleMoment

/-! Arbitrary fixed divisor powers can be paid on the sparse set.
This estimate is independent of the orientation. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def rejectCost (j X : ℕ) :=
  Real.sqrt (54 * (1/(pre X:ℝ)) * logOne X * logOne X^(2^(j*2)))

theorem rejectRapid (j : ℕ) : Rapid (rejectCost j) :=
  ((((Slow.constant 54).times Rapid.preInv).mul Slow.log).mul (Slow.log.pow _)).sqrt

theorem reject_nn (X n : ℕ) : 0 ≤ reject X n := by rw [reject]; split <;> norm_num

theorem rejectCost_nn (j X : ℕ) : 0 ≤ rejectCost j X := Real.sqrt_nonneg _

theorem reject_weight {o : Mode} {X : ℕ} (h : o.Band X 1) (j : ℕ) :
    ∑ n ∈ ambient X, reject X n * peak X n ^ j ≤ X * rejectCost j X := by
  have hl := logOne_pos X
  have hn := rejectCost_nn j X
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
  simp only [← pow_mul]
  have hh := mul_le_mul (rejected_total h) (peak_moment h.ge (j*2))
    (sum_nonneg fun _ _ => pow_nonneg (peak_pos _ _) _) (by positivity)
  refine hh.trans (le_of_eq ?_)
  rw [mul_pow,rejectCost,Real.sq_sqrt (by positivity)]
  ring

#print axioms reject_weight
#print axioms rejectRapid
end EHReflect.Arithmetic
