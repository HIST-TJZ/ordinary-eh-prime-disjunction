import EHReflect.WeightConclusion

/-! A free power of two for the cut count. Its square is the ratio between the switching and sieve widths. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Moments.Balanced

variable {m z I : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem ratioStep (h : 50*z+2*I=64*m) :
    width (2^m) / band (2^z) = (Four.dy I)^2 := by
  rw [width,band,radius,radius,Four.dy,Four.dy,Four.dy,← pow_mul,← pow_mul,← pow_mul,
    Nat.mul_comm m,Nat.mul_comm z,Nat.mul_comm I,← h,pow_add]
  field_simp

theorem liftWidth (h : 50*z+2*I=64*m) (hz : 1 ≤ z) :
    width (2^m) ≤ band (2^z) := by
  apply (div_le_one (band_pos (pairGe hz))).mp
  rw [ratioStep h]
  exact pow_le_one₀ (Four.dy_pos I).le (Four.dy_le I)

theorem cutCost {b d : ℝ} (h : b/d=(Four.dy I)^2) (hC : 0 ≤ C) :
    Balanced.cost (2^I) C (charge*C*b) d ≤ 6*C*charge*Four.dy I := by
  have hx : Four.dy I * ((2^I:ℕ):ℝ) = 1 := by
    rw [← radius,rad]; field_simp
  have hu : 2*C/((2^I:ℕ):ℝ) = 2*C*Four.dy I := by
    rw [← radius,rad,← div_eq_mul_one_div]
  rw [Balanced.cost,hu,mul_div_assoc (charge*C) b,h,mul_assoc (4:ℝ) _ ((2^I:ℕ):ℝ),
    mul_assoc (charge*C),sq,mul_assoc (Four.dy I),hx,mul_one]
  linarith only [mul_le_mul_of_nonneg_right charge_ge (mul_nonneg hC (Four.dy_pos I).le)]

#print axioms ratioStep
#print axioms liftWidth
#print axioms cutCost
end EHReflect.Resolution.Separate
