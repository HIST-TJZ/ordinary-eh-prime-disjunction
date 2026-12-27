import EHReflect.ThinRows
import EHReflect.ShortConclusion

/-! Cost separation at a finite rank independent of the small factor threshold. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit Filter Topology Set

variable {β : Type*} {a τ d b : ℝ} {r : Row β Pair} {w : Pair} {R : ℕ}

def earned (a τ d : ℝ) (w : Pair) :=
  indicator3 d (first w) * Speed.upper a τ d w

theorem earned_nn (a τ d : ℝ) (w : Pair) : 0 ≤ earned a τ d w :=
  mul_nonneg (indicator3_nn _ _) (Speed.upper_nn _ _ _ _)

theorem pure_four (a : ℝ) (l : Parts) : testFour (sieveProfile a) l ≤ 16^l.length := by
  have hh : ∀ x : ℝ, |diff l (sieveProfile a) x| ≤ 2^l.length := by
    induction l with
    | nil =>
      intro x
      rw [diff_nil,abs_of_nonneg (profile_bounded _ _).1,List.length_nil,pow_zero]
      exact (profile_bounded _ _).2
    | cons t l ih =>
      intro x
      rw [diff_cons,List.length_cons,pow_succ]
      exact (abs_sub _ _).trans ((add_le_add (ih x) (ih (x+t))).trans_eq (by ring))
  have hp := pow_le_pow_left₀ (abs_nonneg _) (hh 0) 4
  rw [Even.pow_abs (by decide : Even 4),← pow_mul,mul_comm, pow_mul,
    show (2:ℝ)^4 = 16 by norm_num] at hp
  exact hp

theorem high (a : ℝ) (hl : R < (last w).length) :
    earned a τ d w ≤ Four.dy R * Tilt.moment τ d last first 32 w := by
  have h₀ : indicator3 d (first w) ≤ 1 := by unfold indicator3; split <;> norm_num
  apply le_trans (mul_le_of_le_one_left (Speed.upper_nn a τ d w) h₀)
  unfold Speed.upper Speed.gain Tilt.moment
  by_cases hw : w ∈ {w | τ ≤ least (last w) ∧ d ≤ least (first w)}
  · rw [indicator_of_mem hw,indicator_of_mem hw]
    apply (pure_four a (last w)).trans
    have ht : Four.dy (last w).length ≤ Four.dy R :=
      pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl.le
    apply le_trans _ (mul_le_mul_of_nonneg_right ht (by positivity))
    rw [Four.dy,← mul_pow]
    norm_num
  rw [indicator_of_not_mem hw,indicator_of_not_mem hw,mul_zero]

theorem low (a : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hl : (last w).length ≤ R) (hs : |(last w).sum-1| ≤ 1/2) :
    Speed.upper a τ d w ≤ ∑ n ∈ range R,
      Speed.piece τ b last first (testFour (sieveProfile a)) n (projectLast w) := by
  have hp := fun n (_ : n ∈ range R) => Speed.piece_nn (b:=b) hτ reverseFacing
    (testFour_nn (sieveProfile a)) n (projectLast w)
  by_cases hx : w ∈ {w | τ ≤ least (last w) ∧ d ≤ least (first w)}
  · rw [Speed.upper,Speed.gain,indicator_of_mem hx]
    have hn : (last w).length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply le_trans _ (single_le_sum hp (mem_range.mpr (show n < R by omega)))
    have h₂ : 2*(τ/2) ≤ least (last w) := by linarith only [hx.1]
    rw [Speed.piece,marked,show last (projectLast w) = last w from rfl,if_pos e,
      square_rough hb hb' (show b ≤ least (first (projectLast w)) from hb'),mul_one,
      recover (half_pos hτ) (by linarith only [hτ']) h₂ e]
  · rw [Speed.upper,Speed.gain,indicator_of_not_mem hx]
    exact sum_nonneg hp

theorem separate (a d : ℝ) (R : ℕ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hs : |(last w).sum-1| ≤ 1/2) :
    earned a τ d w ≤
      indicator3 d (first w) * (∑ n ∈ range R,
        Speed.piece τ b last first (testFour (sieveProfile a)) n (projectLast w)) +
      Four.dy R * Tilt.moment τ d last first 32 w := by
  rcases le_or_gt (last w).length R with hl|hl
  · exact (mul_le_mul_of_nonneg_left (low a hτ hτ' hb hb' hl hs) (indicator3_nn d _)).trans
      (le_add_of_nonneg_right (mul_nonneg (Four.dy_pos R).le (Tilt.moment_nn _ _ _ _ _ _)))
  · exact (high a hl).trans (le_add_of_nonneg_left (mul_nonneg (indicator3_nn _ _)
      (sum_nonneg fun n _ => Speed.piece_nn hτ reverseFacing (testFour_nn _) n _)))

theorem separate_row (a d : ℝ) (R : ℕ) (hτ : 0 < τ) (hτ' : τ ≤ 1) (hb : 0 < b)
    (hb' : b ≤ 1) (hr : r.Pos) (hs : Holds r (fun w => |(last w).sum-1| ≤ 1/2)) :
    r.eval (earned a τ d) ≤ (∑ n ∈ range R,
      (scopedRow d r).eval (Speed.piece τ b last first (testFour (sieveProfile a)) n)) +
      Four.dy R * r.eval (Tilt.moment τ d last first 32) := by
  simp_rw [scoped_eval]
  unfold Row.eval
  rw [sum_comm (s:=range R),mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases hw : r.w i = 0
  · simp [hw]
  refine (mul_le_mul_of_nonneg_left (separate a d R hτ hτ' hb hb' (hs i hi hw)) (hr i hi)).trans_eq ?_
  rw [mul_add,mul_sum,mul_sum]
  ring

#print axioms earned_nn
#print axioms pure_four
#print axioms high
#print axioms low
#print axioms separate
#print axioms separate_row

end EHReflect.Resolution.Thin
