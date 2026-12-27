import EHReflect.ABudgetOdd
import EHReflect.ABudgetProductExact
noncomputable section
namespace EHReflect.Resolution.ABudgetFinePhysical
open Filter Topology MeasureTheory Short Finset Set Tower
open scoped ContDiff
open Path Moments Moments.Completion Opposite ABudget

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates} {s : Bool}
    {m B : ℕ} {c : Parts → ℝ}

def markCharge (B : ℕ) : ℝ := 2+8*(B:ℝ)

theorem fineThirdExactProduct (hp : 2 ≤ m) (hB : 1≤2^B*width m) (hc : FrontData u T r s m c) :
    productMass c 2 ≤ markCharge B * (exactOddCost r.A * width m) := by
  obtain ⟨h₁,h₂⟩ := forwardSharper hp r.nn hc.done
  have hl : 0 < (ones 3).length := by simp
  have ho : Odd (ones 3).length := by simp [show Odd 3 from ⟨1,rfl⟩]
  have he := Balanced.moments (signed_all hc.done.basic _) (signed_sym hc.done.symm _)
    (width_pos hp) (forwardBudget_nn r.nn) h₁ h₂ hB hl (ones_pos 3)
  rw [← odd_moment hc.done.basic _ hl ho,hc.missing,sub_zero,ones_grade,productMass_exact,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<120)] at he
  apply (le_abs_self _).trans
  unfold Balanced.cap at he
  unfold markCharge exactOddCost
  push_cast at he ⊢
  norm_num at he ⊢
  linarith only [he]
#print axioms fineThirdExactProduct
end EHReflect.Resolution.ABudgetFinePhysical
