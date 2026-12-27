import EHReflect.SpeedFourth

/-! The fine index is a fixed power of the carrier. The selected exponent retains the full square-root saving. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {z : ℕ} {ρ : ℝ}

def fineIndex (z : ℕ) := z^176
def position (z : ℕ) := (fineIndex z)^64
def height (z : ℕ) := (z:ℝ)^4600

theorem fineGe (h : Box z ρ) : 2 ≤ fineIndex z :=
  h.two.trans (le_trans (pow_one z).symm.le (pow_le_pow_right₀
    (le_trans (by decide) h.two) (by decide : 1 ≤ 176)))

theorem positionGe (h : Box z ρ) : 64 ≤ position z :=
  le_trans (by decide : 64 ≤ (2:ℕ)^64)
    (pow_le_pow_left₀ (Nat.zero_le _) (fineGe h) 64)

theorem upPosition (h : Box z ρ) : Up z (rad (position z)) (-11264) := by
  rw [position,fineIndex,← pow_mul]
  exact (h.upRad _).raise (by decide)

theorem lastWidth (z : ℕ) : rad (position z) = width (fineIndex z) := by
  simp only [rad,position,width,Nat.cast_pow,one_div,inv_pow]

theorem firstWidth (h : Box z ρ) : rad (position z) ≤ width (bulk z) :=
  (upPosition h).le h.downWidth (by decide)
theorem sieveAbove (h : Box z ρ) : rad (position z) ≤ Opposite.sieve z :=
  (upPosition h).le (downSieve h) (by decide)

theorem upHeight (h : Box z ρ) : Up z (height z) 4600 :=
  ((upBase h.base).pow 4600).raise (by decide)
theorem downHeight (h : Box z ρ) : Down z (height z) 4600 :=
  ((downBase h.base).pow 4600).lower (by decide)

#print axioms upPosition
#print axioms sieveAbove
#print axioms upHeight

end EHReflect.Resolution.Speed
