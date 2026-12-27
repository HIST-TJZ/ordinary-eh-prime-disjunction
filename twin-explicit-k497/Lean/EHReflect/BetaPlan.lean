import EHReflect.BetaGeom

/-! A fixed-scale contradiction budget. All inequalities leave a retained gap of at least one sixteenth. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

structure Plan (j k J L : ℕ) : Prop where
  spacing : j = k+2
  multiple : ∃ n, k = 4*n
  second : due k ≤ 1/4
  boundary : 8*Four.dy J*Sharp.cost j k ≤ 1/8
  space : j+2*J+9 ≤ L

theorem Plan.order {j k J L : ℕ} (h : Plan j k J L) : k ≤ j := by have := h.spacing;omega

theorem costPaid {k : ℕ} (hk : 128*42 ≤ 10*k) : due k ≤ 1/4 := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one rho_pos.le rho_lt.le hk)
    (by positivity : 0 ≤ (2:ℝ)^40)).trans ?_
  rw [pow_mul,rho_unit]
  norm_num

theorem face : Plan 542 540 582 1715 :=
  ⟨rfl,⟨135,rfl⟩,costPaid (by decide),Sharp.paid (by decide) (by decide),by decide⟩

#print axioms Plan.order
#print axioms costPaid
#print axioms face

end EHReflect.Resolution.Beta
