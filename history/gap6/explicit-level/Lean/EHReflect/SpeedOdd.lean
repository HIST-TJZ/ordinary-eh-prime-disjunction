import EHReflect.GeoConclusion

/-! Keep the square root of the actual fine width instead of relaxing the exponent. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Moments.Completion
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {r : Rates} {s : Bool}
    {m p : ℕ} {M A : ℝ} {a c : Parts → ℝ}

theorem oddExact (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A) (hn : a [1] = 0)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Odd w.length) :
    |integralMom a w| ≤ 16*(grade w:ℝ)^4*Completion.budget A*rad m^32 := by
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := interior_explicit (signed_all ha.basic M) (signed_sym ha.symm M)
    (width_pos hm) (width_one hm) (budget_nn hA) h₁ h₂ hlen hpos
  rw [← odd_moment ha.basic M hlen ho,hn,sub_zero] at h
  rw [sqrt_width hm] at h
  exact h

theorem fineThird (hp : 2 ≤ p) (hc : FrontData u T r s p c) :
    productMass c 2 ≤ oddCost r.A * rad p^32 := by
  have h := oddExact hp r.nn hc.done hc.missing (w:=ones 3)
    (by simp) (ones_pos 3) (by simp [show Odd 3 from ⟨1,rfl⟩])
  apply (weighted_mass_le hc.done.positive).trans
  refine (le_abs_self _).trans (h.trans_eq ?_)
  rw [ones_grade]
  norm_num [oddCost]

#print axioms oddExact
#print axioms fineThird

end EHReflect.Resolution.Speed
