import EHReflect.BalanceFine
import EHReflect.TowerEnclosure

noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Short Finset Set Tower
open scoped ContDiff
open Path Moments Moments.Completion Opposite

def oddCharge (p : ℕ) : ℝ := 2+512*(p:ℝ)

theorem fullWidthExact (m : ℕ) : 1 ≤ 2^(64*m)*width (2^m) := by
  rw [width,rad,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul,Nat.mul_comm m,
    mul_one_div,div_self (by positivity)]

variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates} {s : Bool}
    {p : ℕ} {c : Parts → ℝ}

theorem fineThirdExact (hp : 2 ≤ (2:ℕ)^p) (hc : FrontData u T r s (2^p) c) :
    productMass c 2 ≤ oddCharge p * (oddCost r.A * width (2^p)) := by
  obtain ⟨h₁,h₂⟩ := forward_estimates hp r.nn hc.done
  have hl : 0 < (ones 3).length := by simp
  have ho : Odd (ones 3).length := by simp [show Odd 3 from ⟨1,rfl⟩]
  have he := Balanced.moments (signed_all hc.done.basic _) (signed_sym hc.done.symm _)
    (width_pos hp) (budget_nn r.nn) h₁ h₂ (fullWidthExact p) hl (ones_pos 3)
  rw [← odd_moment hc.done.basic _ hl ho,hc.missing,sub_zero,ones_grade] at he
  apply (weighted_mass_le hc.done.positive).trans
  apply (le_abs_self _).trans (he.trans ?_)
  unfold Balanced.cap oddCharge oddCost
  push_cast
  norm_num
  have hC := budget_nn r.nn
  have hb := width_pos hp
  have h : 0 ≤ (2+512*(p:ℝ))*Completion.budget r.A*width (2^p) := by positivity
  nlinarith only [h]

theorem oddCharge_up (p : ℕ) (hp : p ≤ 63) : Up 2 (oddCharge p) 15 := by
  constructor
  · norm_num
  · unfold oddCharge
    positivity
  · unfold oddCharge
    norm_num
    have hx : (p:ℝ) ≤ 63 := by exact_mod_cast hp
    linarith

#print axioms fineThirdExact
#print axioms oddCharge_up
end EHReflect.Resolution.ABudget
