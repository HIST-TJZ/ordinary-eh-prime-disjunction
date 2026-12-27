import EHReflect.SupportProduct
import EHReflect.SupportUpper

/-! Separate a small opposing part, the fine sieve, and the high values of the actual coarse square. Only two terms require division by the product cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Opposite Speed

def trimmed (a t : ℝ) := marked first last a 2 (clip t)

variable {a t f τ b W : ℝ} {w : Pair} {β : Type*}

theorem identity (a t : ℝ) (w : Pair) : trimmed a t w = clip t (first w)*wide a w := by
  rw [trimmed,wide,marked,marked]
  split <;> ring

theorem third_bound (ht : 0 < t) (a : ℝ) (w : Pair) :
    trimmed a t w ≤ (1/t)*third a w := by
  rw [identity,thirdWide,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (clip_div ht w.1.2) (wide_nn _ _)

theorem high (hW : 0 < W) (hw : τ ≤ least (last w)) (hb : b ≤ least (first w))
    (hℓ : (first w).length = 3) (hp : (first w).prod ≤ 8)
    (hs : W ≤ square a (last w)) (t : ℝ) :
    trimmed a t w ≤ (48/W)*Speed.upper a τ b w := by
  have he : w ∈ {w | τ ≤ least (last w) ∧ b ≤ least (first w)} := ⟨hw,hb⟩
  have hx : trimmed a t w ≤ 48*square a (last w) := by
    rw [identity]
    apply (mul_le_of_le_one_left (wide_nn _ _) (clip_le _ _)).trans
    rw [wide,marked,if_pos (show (first w).length = 2+1 from hℓ)]
    apply mul_le_mul_of_nonneg_right _ (square_nn _ _)
    norm_num [Nat.factorial]
    linarith only [hp]
  refine hx.trans ?_
  rw [Speed.upper,Speed.gain,indicator_of_mem he,div_mul_eq_mul_div,le_div_iff₀ hW]
  refine (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 48) (square_nn _ _))).trans_eq ?_
  rw [square,testFour]
  ring

theorem divide (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W)
    (h₁ : |(first w).sum-1| ≤ 1) :
    trimmed a t w ≤ (1/t)*((tiny τ).indicator (third a) w + W*third f w) +
      (48/W)*Speed.upper a τ b w := by
  have hx : 0 ≤ (tiny τ).indicator (third a) w := indicator_nonneg
    (fun _ _ => third_pos _ _) _
  have hz := mul_nonneg hW.le (third_pos f w)
  have hu := mul_nonneg (show 0 ≤ 48/W by positivity) (Speed.upper_nn a τ b w)
  have hm := mul_nonneg (one_div_nonneg.mpr ht.le) (add_nonneg hx hz)
  by_cases ho : w ∈ tiny τ
  · rw [indicator_of_mem ho]
    exact (third_bound ht _ _).trans ((mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hz) (by positivity)).trans (le_add_of_nonneg_right hu))
  have hw : τ ≤ least (last w) := le_of_not_gt ho
  by_cases hℓ : (first w).length = 3
  · obtain ⟨hp,hb₁⟩ := threeProd (show posList (first w) from w.1.2) hℓ
      (by linarith only [(abs_le.mp h₁).2]) hb hb'
    rcases hb₁ with h|h
    · rcases le_total (square a (last w)) W with h₂|h₂
      · exact (third_bound ht _ _).trans ((mul_le_mul_of_nonneg_left
          ((fineSide hf hf' hτ hw h₂).trans (le_add_of_nonneg_left hx))
          (by positivity)).trans (le_add_of_nonneg_right hu))
      · exact (high hW hw h hℓ hp h₂ _).trans (le_add_of_nonneg_left hm)
    · rw [identity,clip_zero ht (h.trans hc),zero_mul]
      exact add_nonneg hm hu
  have he : trimmed a t w = 0 := by
    rw [trimmed,marked,if_neg (show (first w).length ≠ 2+1 from hℓ)]
  rw [he]
  exact add_nonneg hm hu

theorem sum {R : Row β Pair} (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ 1))
    (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W) (x : ℝ) :
    R.eval (trimmed x t) ≤ (1/t)*(R.eval ((tiny τ).indicator (third x)) +
      W*R.eval (third f)) + (48/W)*R.eval (Speed.upper x τ b) := by
  rw [← Row.smul,← Row.add,← Row.smul,← Row.smul,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (divide hf hf' hτ ht hb hb' hc hW (hs i hi hw)) (hp i hi)

#print axioms third_bound
#print axioms high
#print axioms divide
#print axioms sum

end EHReflect.Resolution.Support
