import EHReflect.LocalSector

/-! On a fringe rectangle, charge the column with a genuine small mark at the more favorable rate. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X Y Z i j : ℕ} {r u : ℝ}

theorem balance {x y a c P Q : ℝ} (hu : 0 < u) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hp : 0 ≤ P) (hq : 0 ≤ Q) (hx : x^2 ≤ a^4 * P) (hy : y^2 ≤ c^4 * Q) :
    |x*y| ≤ a*c*(u*(c^2*P) + u⁻¹*(a^2*Q)) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow (a*c)]
  apply (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans
  rw [show a^4*P*(c^4*Q) = (a*c)^2*(u*(c^2*P)*(u⁻¹*(a^2*Q))) by field_simp;ring]
  exact mul_le_mul_of_nonneg_left (product_square _ _) (sq_nonneg _)

theorem small_square (hr : BandRoom X r) (hY : ResidualInt X Y)
    (hi : InScale X r Y i) (hi' : 0 < i) (F : ℝ → ℝ) :
    (weightAt X 1 F Y)^2 ≤ (dy i)^4 * (r^2*energyAt X r 1 F i Y) := by
  have hh := hi.bottom_le.resolve_left hi'.ne'
  have he := boost_gain hr.window.log_pos zero_lt_one (bandTop_pos hr.pos i)
    ((bandTop_le hr.pos i).trans_lt hr.small) hY hh F
  apply he.trans_eq
  unfold energyAt bandTop
  ring

def arm (X : ℕ) (r u : ℝ) (F G : ℝ → ℝ) (i j : ℕ) (s : Bool) (Y Z : ℕ) :=
  u * (r^2 * ((dy j)^2 * pairHalf X r F i j s Y Z)) +
    u⁻¹ * ((dy i)^2 * Marked.halfBand X r G j i (!s) Y Z)

def major (X : ℕ) (r u : ℝ) (F G : ℝ → ℝ) (i j Y Z : ℕ) :=
  if i = 0 then arm X r u G F j i false Y Z else arm X r u F G i j true Y Z

theorem arm_nn (hu : 0 < u) (X : ℕ) (r : ℝ) (F G : ℝ → ℝ) (i j : ℕ)
    (s : Bool) (Y Z : ℕ) : 0 ≤ arm X r u F G i j s Y Z := by
  have hp : 0 ≤ pairHalf X r F i j s Y Z := by
    unfold pairHalf
    split
    · exact mul_nonneg (Arithmetic.energy_nn _ _ _ _ _ _) (rough_nn _ _ _ _)
    · exact mul_nonneg (rough_nn _ _ _ _) (Arithmetic.energy_nn _ _ _ _ _ _)
  have hq : 0 ≤ Marked.halfBand X r G j i (!s) Y Z := by
    unfold Marked.halfBand
    split
    · exact mul_nonneg (Marked.energy_nn _ _ _ _ _) (rough_nn _ _ _ _)
    · exact mul_nonneg (rough_nn _ _ _ _) (Marked.energy_nn _ _ _ _ _)
  unfold arm
  positivity

#print axioms balance
#print axioms small_square
#print axioms arm_nn

end EHReflect.Resolution.Localize
