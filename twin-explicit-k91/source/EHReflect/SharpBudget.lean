import EHReflect.SharpTail
import EHReflect.SharpFifth

/-! The complete constant of the marked arithmetic tail before multiplying by its reciprocal width. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tower SizedLimit

theorem unit_bound {j k : ℕ} (h : k ≤ j) :
    Up 2 (unitCost 26 (101/50) (edge j k)) (33+j) := by
  have he : Four.width j ≤ Four.width k := div_le_div_of_nonneg_right
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) h) (by norm_num)
  have hp := edge_pos j k
  refine ⟨le_rfl,by unfold unitCost SizedLimit.cap;positivity,?_⟩
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_natCast,unitCost,edge,min_eq_left he,
    Four.width,Four.dy,one_div,inv_pow]
  have ht : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  simp only [SizedLimit.cap, div_eq_mul_inv, mul_inv_rev, inv_inv]
  norm_num
  linarith only [ht]

theorem paid {j k J : ℕ} (h : k ≤ j) (hJ : 40+j ≤ J) :
    8*Four.dy J*Sharp.cost j k ≤ 1/8 := by
  have u := (unit_bound h).add (unit_bound h)
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (upDy J)).mul u).eighth (by omega)

variable {j k J L : ℕ}

structure Plan (j k J L : ℕ) : Prop where
  spacing : j = k+2
  second : Fifth.due (2^31) k ≤ 1/8
  boundary : 8*Four.dy J*Sharp.cost j k ≤ 1/8
  space : j+2*J+9 ≤ L

theorem Plan.order (h : Plan j k J L) : k ≤ j := by have := h.spacing;omega


#print axioms unit_bound
#print axioms paid
#print axioms Plan.order
end EHReflect.Resolution.Sharp
