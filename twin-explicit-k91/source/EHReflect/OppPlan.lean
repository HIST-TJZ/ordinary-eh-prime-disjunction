import EHReflect.OppLimit

/-! The alternate forward estimate makes the two central profiles independent of the previous fractional-rank cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Weighted Separate Leibniz Geo 

structure Plan (j k J L : ℕ) : Prop where
  spacing : j = k+2
  positive : 0 < J
  boundary : 8*Four.dy J*Localize.cost (edge j k) (Localize.pay j) ≤ 1/8
  space : j+2*J+9 ≤ L

theorem Plan.order {j k J L : ℕ} (h : Plan j k J L) : k ≤ j := by have := h.spacing; omega

theorem choicePlan : Plan 2 0 35 81 :=
  ⟨rfl,by decide,Localize.paid (by decide) (by decide),by decide⟩

#print axioms Plan.order
#print axioms choicePlan

end EHReflect.Resolution.Alternate
