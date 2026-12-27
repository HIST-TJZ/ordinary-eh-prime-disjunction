import EHReflect.BalanceBill

/-! Coarse and fine powers for the rescaled fourth moment. All parameters are chosen before the arithmetic limit. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Tilt Path

variable {z : ℕ} {ρ : ℝ}

def thread (z : ℕ) := rad (z^258)
def fineIndex (z : ℕ) := z^16
def position (z : ℕ) := (fineIndex z)^64
def threshold (z : ℕ) := rad (z^390)
def cutoff (z : ℕ) := threshold z/400
def height (z : ℕ) := (z:ℝ)^644

theorem fineGe (h : Box z ρ) : 2 ≤ fineIndex z :=
  h.two.trans (le_trans (pow_one z).symm.le (pow_le_pow_right₀
    (le_trans (by decide) h.two) (by decide : 1 ≤ 16)))

theorem positionGe (h : Box z ρ) : 64 ≤ position z :=
  le_trans (by decide : 64 ≤ (2:ℕ)^64)
    (pow_le_pow_left₀ (Nat.zero_le _) (fineGe h) 64)

theorem upPosition (h : Box z ρ) : Up z (rad (position z)) (-1024) := by
  rw [position,fineIndex,← pow_mul]
  exact (h.upRad _).raise (by decide)

theorem lastWidth (z : ℕ) : rad (position z) = width (fineIndex z) := by
  simp only [rad,position,width,Nat.cast_pow,one_div,inv_pow]

theorem firstWidth (h : Box z ρ) : rad (position z) ≤ width (bulk z) :=
  (upPosition h).le h.downWidth (by decide)

theorem downSieve (h : Box z ρ) : Down z (cutoff z) (-391) :=
  ((h.downRad 390).div (h.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num))
    (by norm_num)).lower (by decide)

theorem cutoffSmall (h : Box z ρ) : cutoff z ≤ threshold z/200 :=
  div_le_div_of_nonneg_left (h.downRad 390).pos.le (by norm_num) (by norm_num)

theorem cutoffAbove (h : Box z ρ) : rad (position z) ≤ cutoff z :=
  (upPosition h).le (downSieve h) (by decide)

theorem upHeight (h : Box z ρ) : Up z (height z) 644 :=
  ((upBase h.base).pow 644).raise (by decide)
theorem downHeight (h : Box z ρ) : Down z (height z) 644 :=
  ((downBase h.base).pow 644).lower (by decide)

#print axioms upPosition
#print axioms cutoffAbove
#print axioms upHeight


theorem upCutoff (h : Box z ρ) : Up z (cutoff z) (-390) := by
  refine ⟨h.base,(downSieve h).pos.le,?_⟩
  exact (div_le_self (h.downRad 390).pos.le (by norm_num : (1:ℝ) ≤ 400)).trans
    (h.upRad 390).hi

theorem thresholdSmall (h : Box z ρ) : threshold z ≤ 1/64 :=
  (h.upRad 390).le ((downOne h.base).div
    (h.smallConst (by norm_num : (0:ℝ) ≤ 64) (by norm_num)) (by norm_num)) (by decide)

theorem thread_lt (h : Box z ρ) : thread z < 1 := by
  have hu := (h.upRad 258).le ((downOne h.base).div (upBase h.base) (basePos h.base))
    (by decide)
  exact lt_of_le_of_lt hu ((div_lt_one (basePos h.base)).mpr (by linarith only [h.base]))

theorem cutoff_small (h : Box z ρ) : 4*cutoff z ≤ thread z :=
  ((h.smallConst (by norm_num : (0:ℝ) ≤ 4) (by norm_num)).mul
    (upCutoff h)).le (h.downRad 258) (by decide)

#print axioms thresholdSmall
#print axioms cutoff_small

end EHReflect.Resolution.Balance
