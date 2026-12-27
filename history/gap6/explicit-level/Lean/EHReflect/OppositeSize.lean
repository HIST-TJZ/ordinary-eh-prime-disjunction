import EHReflect.OppositeRows

/-! Polynomial widths suffice in the auxiliary carrier. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

variable {z : ℕ} {ρ : ℝ}

def fineIndex (z : ℕ) := z^25000
def position (z : ℕ) := (fineIndex z)^64
def threshold (z : ℕ) := rad (z^1100)
def sieve (z : ℕ) := threshold z/400
def height (z : ℕ) := (z:ℝ)^22000

theorem fineGe (h : Box z ρ) : 2 ≤ fineIndex z :=
  h.two.trans (le_trans (pow_one z).symm.le (pow_le_pow_right₀
    (le_trans (by decide) h.two) (by decide : 1 ≤ 25000)))

theorem positionGe (h : Box z ρ) : 64 ≤ position z :=
  le_trans (by decide : 64 ≤ (2:ℕ)^64)
    (pow_le_pow_left₀ (Nat.zero_le _) (fineGe h) 64)

theorem upPosition (h : Box z ρ) : Up z (rad (position z)) (-1600000) := by
  rw [position,fineIndex,← pow_mul]
  exact (h.upRad _).raise (by decide)

theorem lastWidth (z : ℕ) : rad (position z) = width (fineIndex z) := by
  simp only [rad,position,width,Nat.cast_pow,one_div,inv_pow]

theorem firstWidth (h : Box z ρ) : rad (position z) ≤ width (bulk z) :=
  (upPosition h).le h.downWidth (by decide)

theorem downSieve (h : Box z ρ) : Down z (sieve z) (-1101) :=
  ((h.downRad 1100).div (h.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num))
    (by norm_num)).lower (by decide)

theorem sieveSmall (h : Box z ρ) : sieve z ≤ threshold z/200 :=
  div_le_div_of_nonneg_left (h.downRad 1100).pos.le (by norm_num) (by norm_num)

theorem sieveAbove (h : Box z ρ) : rad (position z) ≤ sieve z :=
  (upPosition h).le (downSieve h) (by decide)

theorem upHeight (h : Box z ρ) : Up z (height z) 22000 :=
  ((upBase h.base).pow 22000).raise (by decide)
theorem downHeight (h : Box z ρ) : Down z (height z) 22000 :=
  ((downBase h.base).pow 22000).lower (by decide)

#print axioms upPosition
#print axioms sieveAbove
#print axioms upHeight

end EHReflect.Resolution.Opposite
