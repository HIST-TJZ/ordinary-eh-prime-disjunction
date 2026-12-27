import EHReflect.BandCover

/-! Weighted AM--GM on a single selected level or a pair of levels.
The weights leave only summable factors. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Four

theorem product_square (x y : ℝ) : x*y ≤ (x+y)^2 := by
  nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]

theorem single_am {x a P : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ P)
    (hx : x^2 ≤ a^4 * P) : |x| ≤ a * (P + a^2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  exact hx.trans ((le_of_eq (show a^4*P = a^2*(P*a^2) by ring)).trans
    (mul_le_mul_of_nonneg_left (product_square _ _) (sq_nonneg _)))

theorem pair_am {x y a c P Q : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : x^2 ≤ a^4 * P) (hy : y^2 ≤ c^4 * Q) :
    |x*y| ≤ a*c*(c^2*P + a^2*Q) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow (a*c)]
  apply (mul_le_mul hx hy (sq_nonneg _) (by positivity)).trans
  rw [show a^4 * P * (c^4 * Q) = (a*c)^2 * (c^2*P*(a^2*Q)) by ring]
  exact mul_le_mul_of_nonneg_left (product_square _ _) (sq_nonneg _)

def energyAt (X : ℕ) (r s : ℝ) (F : ℝ → ℝ) (i Y : ℕ) :=
  boostAt X (bandTop r i) s F Y

def roughAt (X : ℕ) (r : ℝ) (i Y : ℕ) := shieldAt X (bandFloor X r i) Y

def pairedBand (X : ℕ) (r : ℝ) (F G : ℝ → ℝ) (i j Y Z : ℕ) :=
  (dy j)^2 * (energyAt X r 1 F i Y * roughAt X r j Z) +
  (dy i)^2 * (roughAt X r i Y * energyAt X r 1 G j Z)

variable {X i j Y Z : ℕ} {r : ℝ}

theorem energy_nn (X : ℕ) (r s : ℝ) (F : ℝ → ℝ) (i Y : ℕ) :
    0 ≤ energyAt X r s F i Y := boost_nonneg _ _ _ _ _

theorem rough_nn (X : ℕ) (r : ℝ) (i Y : ℕ) : 0 ≤ roughAt X r i Y :=
  shield_nn _ _ _

theorem pairedBand_nn (X : ℕ) (r : ℝ) (F G : ℝ → ℝ) (i j Y Z : ℕ) :
    0 ≤ pairedBand X r F G i j Y Z :=
  add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (energy_nn _ _ _ _ _ _) (rough_nn _ _ _ _)))
    (mul_nonneg (sq_nonneg _) (mul_nonneg (rough_nn _ _ _ _) (energy_nn _ _ _ _ _ _)))

theorem pairedBand_le (hr : BandRoom X r) (hY : ResidualInt X Y) (hZ : ResidualInt X Z)
    (hi : InScale X r Y i) (hj : InScale X r Z j) (F G : ℝ → ℝ) :
    |weightAt X 1 F Y * weightAt X 1 G Z| ≤ dy i * dy j * pairedBand X r F G i j Y Z := by
  simp only [pairedBand,roughAt,hi.rough hr hY,hj.rough hr hZ,mul_one,one_mul]
  exact pair_am (dy_pos _).le (dy_pos _).le (energy_nn _ _ _ _ _ _) (energy_nn _ _ _ _ _ _)
    (hi.square hr hY hr.small.le F) (hj.square hr hZ hr.small.le G)

#print axioms pairedBand_le
end EHReflect.Arithmetic
