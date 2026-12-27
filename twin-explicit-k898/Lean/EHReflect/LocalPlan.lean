import EHReflect.LocalTail

/-! Balance the price on the positive band against the unrestricted price on its partner. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

def pay (j : ℕ) : ℝ := 2^(j/2+6)

theorem pay_pos (j : ℕ) : 0 < pay j := by unfold pay; positivity

theorem paid {j k J : ℕ} (h : k ≤ j) (hJ : j+68 ≤ 2*J) :
    8*Four.dy J*cost (edge j k) (pay j) ≤ 1/8 := by
  have a := ((upBase (le_refl (2:ℝ))).pow (j/2+6)).mul
    ((upBase (le_refl (2:ℝ))).pow 21)
  have b := ((downBase (le_refl (2:ℝ))).pow (j/2+6)).inv.mul (Sharp.unit_bound h)
  have u := a.add b
  refine (((up2 8 3 (by norm_num) (by norm_num)).mul (upDy J)).mul u).eighth ?_
  push_cast
  omega

structure Plan (j k J L : ℕ) : Prop where
  spacing : j = k+2
  multiple : ∃ n, k = 4*n
  second : Beta.due k ≤ 1/4
  positive : 0 < J
  boundary : 8*Four.dy J*cost (edge j k) (pay j) ≤ 1/8
  space : j+2*J+9 ≤ L

theorem Plan.order {j k J L : ℕ} (h : Plan j k J L) : k ≤ j := by have := h.spacing; omega

theorem face : Plan 542 540 305 1161 :=
  ⟨rfl,⟨135,rfl⟩,Beta.costPaid (by decide),by decide,
    paid (by decide) (by decide),by decide⟩

#print axioms pay_pos
#print axioms paid
#print axioms Plan.order
#print axioms face

end EHReflect.Resolution.Localize
