import EHReflect.RadiusResidual
import EHReflect.RadiusTile

/-! Split the product with a factor proportional to the actual reciprocal minimum on the discarded side. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate

variable {L : ℕ} {ρ : ℝ}

theorem shared (x y t : ℝ) (ht : 0 < t) :
    |x*y| ≤ multiplier*(x^2*(1/t)) + multiplier⁻¹*(t*y^2) := by
  let P := multiplier/t
  have hm := positive
  have hp : 0 < P := by unfold P;positivity
  have he : |x*y| ≤ P*x^2+P⁻¹*y^2 := by
    rw [abs_mul]
    apply le_of_mul_le_mul_left _ hp
    rw [mul_add,← mul_assoc _ P⁻¹,mul_inv_cancel₀ hp.ne',one_mul]
    have hh := sq_nonneg (P*|x|-|y|)
    rw [sub_sq,mul_pow,sq_abs,sq_abs] at hh
    linarith only [hh,mul_nonneg hp.le (mul_nonneg (abs_nonneg x) (abs_nonneg y))]
  exact he.trans_eq (by unfold P;rw [inv_div];ring)

theorem radius_exact (hρ : Down 2 ρ (-L)) {t : Parts} (ht : ρ ≤ least t) :
    radius (2^L) t = 1/least t := by
  have hx : 1/(↑((2:ℕ)^L):ℝ) ≤ least t := by
    rw [Nat.cast_pow,Nat.cast_ofNat,one_div,← inv_pow,← one_div]
    exact ((upDy L).le hρ le_rfl).trans ht
  rw [radius,inverseAt,max_eq_right hx]

theorem arm_nn (ρ : ℝ) (r L : ℕ) (x : Pair → Parts) (F : ℝ → ℝ) (w : Pair) :
    0 ≤ multiplier * chargeCut ρ r (2^L) x F w :=
  mul_nonneg positive.le (mul_nonneg (cutNN _ _ _ _ _) (rad_nn _))

#print axioms shared
#print axioms radius_exact
#print axioms arm_nn

end EHReflect.Resolution.Radius
