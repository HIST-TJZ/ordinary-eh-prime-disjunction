import EHReflect.BalanceCost

/-! Product cutoff and its logarithmic cost at the new width. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path Tower Tilt

variable {z : ℕ} {ρ : ℝ}

theorem log_price (h : Box z ρ) : Up z (Real.log (1/thread z)) 2 := by
  have hx := (h.downRad 258).pos
  have hu := log_inv_nn hx (thread_lt h).le
  refine ⟨h.base,hu,?_⟩
  rw [thread,rad,one_div_one_div,Nat.cast_pow,Real.log_pow]
  have hp := Real.log_le_sub_one_of_pos (basePos h.base)
  have hn := Real.log_nonneg (baseOne h.base)
  have hw := (h.smallConst (by norm_num : (0:ℝ) ≤ 258) (by norm_num)).mul
    (show Up z (Real.log z) 1 from ⟨h.base,hn,by rw [zpow_one];linarith⟩)
  simpa only [Nat.cast_ofNat] using hw.hi

theorem face (h : Box z ρ) : Up z (Support.faceCost (numericRates.A/width (bulk z)) (thread z)) (-122) := by
  have hB := h.rate.div h.downWidth
  have ht := h.upRad 258
  have h₁ := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have h₂ := h.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₃ := (hB.mul (h₂.mul ht)).mul (h₁.mul ((log_price h).pow 2))
  exact ((hB.mul (h₁.mul ht)).add h₃).raise (by decide)


#print axioms log_price
#print axioms face
end EHReflect.Resolution.Balance
