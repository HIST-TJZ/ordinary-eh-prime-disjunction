import EHReflect.BalanceProbe

/-! The fine odd moment costs one full power of the width times the explicit depth allowance. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path Moments Opposite Moments.Completion

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates} {s : Bool}
    {p : ℕ} {c : Parts → ℝ}

theorem fineThird (h : Depth p) (hp : 2 ≤ p) (hc : FrontData u T r s p c) :
    productMass c 2 ≤ charge * (oddCost r.A * width p) := by
  obtain ⟨h₁,h₂⟩ := forward_estimates hp r.nn hc.done
  have hl : 0 < (ones 3).length := by simp
  have ho : Odd (ones 3).length := by simp [show Odd 3 from ⟨1,rfl⟩]
  have he := h.integral hp (signed_all hc.done.basic _) (signed_sym hc.done.symm _)
    (budget_nn r.nn) h₁ h₂ hl (ones_pos 3)
  rw [← odd_moment hc.done.basic _ hl ho,hc.missing,sub_zero,ones_grade] at he
  apply (weighted_mass_le hc.done.positive).trans
  have hr := charge_pos
  have hv := width_pos hp
  have hu := budget_nn r.nn
  apply (le_abs_self _).trans (he.trans ?_)
  norm_num [oddCost]
  linarith only [show 0 ≤ charge*Completion.budget r.A*width p by positivity]

#print axioms fineThird
end EHReflect.Resolution.Balance
