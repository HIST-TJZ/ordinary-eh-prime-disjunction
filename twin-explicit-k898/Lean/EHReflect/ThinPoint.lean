import EHReflect.ThinSplit

/-! Retain the indicator of the first list in the cost from completing the square. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit Filter Topology Set Path Moments Opposite Support Quadratic

variable {a t f τ b W : ℝ} {w : Pair} {β : Type*}

theorem capped_point (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W)
    (h₁ : |(first w).sum-1| ≤ 1) :
    trimmed a t w ≤ (tiny τ).indicator (Opposite.wide a) w +
      (W*third f w + (2/W)*earned a τ b w) := by
  have hx : 0 ≤ (tiny τ).indicator (Opposite.wide a) w := indicator_nonneg
    (fun _ _ => wide_nn _ _) _
  have hz := mul_nonneg hW.le (third_pos f w)
  have hu := mul_nonneg (show 0 ≤ 2/W by positivity) (earned_nn a τ b w)
  have hm := add_nonneg hx (add_nonneg hz hu)
  by_cases ho : w ∈ tiny τ
  · rw [indicator_of_mem ho]
    exact (Quadratic.bound _ _ _).trans (le_add_of_nonneg_right (add_nonneg hz hu))
  have hw : τ ≤ least (last w) := le_of_not_gt ho
  by_cases hℓ : (first w).length = 3
  · have h := (threeProd (show posList (first w) from w.1.2) hℓ
      (by linarith only [(abs_le.mp h₁).2]) hb hb').2
    rcases h with h|h
    · rw [earned,indicator3,if_pos ⟨hℓ,h⟩,one_mul]
      exact (Quadratic.bound _ _ _).trans ((rough hf hf' hτ hW hw h hℓ _).trans
        (le_add_of_nonneg_left hx))
    rw [identity,clip_zero ht (h.trans hc),zero_mul]
    exact hm
  have he : trimmed a t w = 0 := by
    rw [trimmed,marked,if_neg (show (first w).length ≠ 2+1 from hℓ)]
  rw [he]
  exact hm

theorem capped_sum {R : Row β Pair} (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ 1))
    (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (ht : 0 < t)
    (hb : 0 < b) (hb' : b ≤ 1) (hc : 4*b ≤ t) (hW : 0 < W) (x : ℝ) :
    R.eval (trimmed x t) ≤ R.eval ((tiny τ).indicator (Opposite.wide x)) +
      (W*R.eval (third f) + (2/W)*R.eval (earned x τ b)) := by
  rw [← Row.smul,← Row.smul,← Row.add,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (capped_point hf hf' hτ ht hb hb' hc hW (hs i hi hw)) (hp i hi)


#print axioms capped_point
#print axioms capped_sum

end EHReflect.Resolution.Thin
