import EHReflect.BetaIntegral
import EHReflect.BetaScale
import EHReflect.BetaCharge

/-! Combine both real estimates on each block of the singleton projection. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a c : Ω → Parts}
    {k n : ℕ}

theorem squareBound (h : Projection μ a c cap) (hk : k=4*n) (m : ℕ) :
    BudgetBound (μ.restrict (blocks a c (m,0))) (fun z => leftTest (a z).length (Q (bump k) (a z)))
      (squareBill k m) := by
  obtain ⟨j,hj⟩ := h.adjust (w:=fun i => (3/4:ℝ)^i) capNN (m,0)
    (fun _ => by positivity) (rankSq_test (bumpTest k)) (fun _ => sq_nonneg _)
  apply hj.mono
  rw [show dy (0:ℕ) = 1 by simp [dy],div_one]
  have hu := realCost hk m j
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (by norm_num : (0:ℝ) ≤ 200)) capNN).trans ?_
  have hr := rho_pos
  rw [squareBill,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by norm_num [cap,Sharp.allowance]) (by positivity)

theorem block (h : Projection μ a c cap) (hk : k=4*n)
    (hi : Integrable (fun w => Q (bump k) (a w) * Four.single (c w)) μ) (m : ℕ) :
    (∫ w in blocks a c (m,0), ‖Q (bump k) (a w) * Four.single (c w)‖ ∂μ)
      ≤ charge k m := by
  have hr := rho_pos
  refine interpolate _ (fun w => (a w).length) (fun w => Q (bump k) (a w))
    (fun w => Four.single (c w)) (by unfold squareBill; positivity)
    (by unfold massBill; positivity) (by unfold charge taper; positivity)
    (bill k m) ?_ hi.integrableOn (squareBound h hk m) (massBound h m)
  intro w
  change |Four.single (c w)| ≤ 1/2
  unfold Four.single rankOne
  split <;> norm_num [abs_of_pos (by norm_num : (0:ℝ)<1/2)]

#print axioms squareBound
#print axioms block

end EHReflect.Resolution.Beta
