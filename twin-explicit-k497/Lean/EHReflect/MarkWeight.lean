import EHReflect.CutsConclusion

/-! Keep the square of the band scale on every marked term. The unmarked square has coefficient one. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four

def factorAt (r : ℝ) (p : ℕ) := if p = 1 then 1 else r^2

def batch (X : ℕ) (a r : ℝ) (F : ℝ → ℝ) : Batch where
  K := points X a
  pay := fun p => factorAt r p * pulse X a p
  slot := (boost X a 1 F).slot

def energy (X : ℕ) (r : ℝ) (F : ℝ → ℝ) (i Y : ℕ) :=
  (batch X (bandTop r i) r F).read (Real.log X) Y

variable {X Y p i : ℕ} {a r : ℝ} {F : ℝ → ℝ}

theorem factor_nn (r : ℝ) (p : ℕ) : 0 ≤ factorAt r p := by
  unfold factorAt
  split <;> positivity

theorem compare (hr : 0 < r) (hr' : r < 1) (X Y : ℕ) (F : ℝ → ℝ) (i : ℕ) :
    r^2 * boostAt X (bandTop r i) 1 F Y ≤ energy X r F i Y := by
  unfold boostAt energy Batch.read
  rw [mul_sum]
  refine sum_le_sum (s:=points X (bandTop r i)) ?_
  intro p _
  by_cases hd : p ∣ Y
  · rw [if_pos hd,if_pos hd]
    have hh : r^2 ≤ factorAt r p := by
      unfold factorAt
      split
      · exact pow_le_one₀ hr.le hr'.le
      · exact le_rfl
    change r^2 * (pulse X _ p * _) ≤ factorAt r p * pulse X _ p * _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hh (pulse_nn _ _ _)) (sq_nonneg _)
  · rw [if_neg hd,if_neg hd,mul_zero]

theorem plain (X Y : ℕ) (r : ℝ) (F : ℝ → ℝ) (i : ℕ) :
    (weightAt X 1 F Y)^2 ≤ energy X r F i Y := by
  let a := bandTop r i
  let J := batch X a r F
  have hh (q : ℕ) (_ : q ∈ J.K) :
      0 ≤ if q ∣ Y then J.pay q * (J.slot q).actual (Real.log X) (Y/q) else 0 := by
    split
    · exact mul_nonneg (mul_nonneg (factor_nn _ _) (pulse_nn _ _ _)) (sq_nonneg _)
    · exact le_rfl
  have he := single_le_sum hh (show 1 ∈ J.K from mem_insert_self _ _)
  rw [if_pos (one_dvd _),Nat.div_one,show J.pay 1 = 1 by simp [J,batch,pulse,factorAt],one_mul] at he
  simpa only [energy,J,batch,a,boost,tilted,if_true,Batch.read,Lane.squared,weightAt] using he

theorem energy_nn (X : ℕ) (r : ℝ) (F : ℝ → ℝ) (i Y : ℕ) :
    0 ≤ energy X r F i Y := (sq_nonneg _).trans (plain _ _ _ _ _)

theorem square (hi : InScale X r Y i) (hr : BandRoom X r)
    (ht : ResidualInt X Y) (F : ℝ → ℝ) :
    (weightAt X 1 F Y)^2 ≤ (dy i)^4 * energy X r F i Y := by
  rcases hi.bottom_le with h|h
  · subst i
    simpa only [dy,pow_zero,one_pow,one_mul] using plain X Y r F 0
  have he := boost_gain hr.window.log_pos zero_lt_one (bandTop_pos hr.pos i)
    ((bandTop_le hr.pos i).trans_lt hr.small) ht h F
  have hh := mul_le_mul_of_nonneg_left (compare hr.pos hr.small X Y F i)
    (show 0 ≤ (dy i)^4 by positivity)
  refine he.trans (le_trans (le_of_eq ?_) hh)
  rw [bandTop]
  ring

#print axioms compare
#print axioms plain
#print axioms square

end EHReflect.Resolution.Marked
