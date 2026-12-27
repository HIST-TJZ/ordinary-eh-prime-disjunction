import EHReflect.SpeedFourth

/-! Compare two sieve widths by truncating the actual square instead of its upper bound by rank. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {a f τ b W : ℝ} {w : Pair} {β : Type*}

theorem fineSide (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (hw : τ ≤ least (last w))
    (hs : square a (last w) ≤ W) : third a w ≤ W*third f w := by
  rw [third,third,marked,marked,square_rough hf (hf'.trans hτ) (hf'.trans hw)]
  split
  · have hp := pos_product w.1.2
    change 0 < (first w).prod at hp
    rw [mul_one,mul_comm W]
    exact mul_le_mul_of_nonneg_left hs (by positivity)
  rw [mul_zero]

theorem highSide (hW : 0 < W) (hw : τ ≤ least (last w)) (hb : b ≤ least (first w))
    (hℓ : (first w).length = 3) (hp : (first w).prod ≤ 8)
    (hs : W ≤ square a (last w)) : third a w ≤ (384/W)*upper a τ b w := by
  have he : w ∈ {w | τ ≤ least (last w) ∧ b ≤ least (first w)} := ⟨hw,hb⟩
  have ht := pos_product w.1.2
  change 0 < (first w).prod at ht
  have hx : third a w ≤ 384*square a (last w) := by
    rw [third,marked,if_pos (show (first w).length = 2+1 from hℓ)]
    apply mul_le_mul_of_nonneg_right _ (square_nn _ _)
    norm_num [Nat.factorial]
    nlinarith only [hp,ht]
  refine hx.trans ?_
  rw [upper,gain,indicator_of_mem he,div_mul_eq_mul_div,le_div_iff₀ hW]
  refine (mul_le_mul_of_nonneg_left hs
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 384) (square_nn _ _))).trans_eq ?_
  rw [square,testFour]
  ring

theorem splitThird (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hW : 0 < W)
    (h₁ : |(first w).sum-1| ≤ 1) :
    third a w ≤ (tiny τ).indicator (third a) w + (4*b)*wide a w + W*third f w +
      (384/W)*upper a τ b w := by
  have hx : 0 ≤ (tiny τ).indicator (third a) w := indicator_nonneg
    (fun _ _ => third_pos _ _) _
  have hy := mul_nonneg (show 0 ≤ 4*b by positivity) (wide_nn a w)
  have hz := mul_nonneg hW.le (third_pos f w)
  have hu := mul_nonneg (show 0 ≤ 384/W by positivity) (upper_nn a τ b w)
  by_cases ho : w ∈ tiny τ
  · rw [indicator_of_mem ho]
    linarith only [hy,hz,hu]
  have hw : τ ≤ least (last w) := le_of_not_gt ho
  by_cases hℓ : (first w).length = 3
  · obtain ⟨hp,hb₁⟩ := threeProd (show posList (first w) from w.1.2) hℓ
      (by linarith only [(abs_le.mp h₁).2]) hb hb'
    rcases hb₁ with h|h
    · rcases le_total (square a (last w)) W with h₂|h₂
      · exact (fineSide hf hf' hτ hw h₂).trans
          ((le_add_of_nonneg_left (add_nonneg hx hy)).trans (le_add_of_nonneg_right hu))
      · exact (highSide hW hw h hℓ hp h₂).trans
          (le_add_of_nonneg_left (add_nonneg (add_nonneg hx hy) hz))
    · exact (thirdSmall h).trans (((le_add_of_nonneg_left hx).trans
        (le_add_of_nonneg_right hz)).trans (le_add_of_nonneg_right hu))
  have he : third a w = 0 := by
    rw [third,marked,if_neg (show (first w).length ≠ 2+1 from hℓ)]
  rw [he]
  exact add_nonneg (add_nonneg (add_nonneg hx hy) hz) hu

theorem sumThird {R : Row β Pair} (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ 1)) {f : ℝ}
    (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hW : 0 < W) (x : ℝ) :
    R.eval (third x) ≤ R.eval ((tiny τ).indicator (third x)) + (4*b)*R.eval (wide x) +
      W*R.eval (third f) + (384/W)*R.eval (upper x τ b) := by
  rw [← Row.smul,← Row.smul,← Row.smul,← Row.add,← Row.add,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : R.w i = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (splitThird hf hf' hτ hb hb' hW (hs i hi hw)) (hp i hi)

#print axioms highSide
#print axioms splitThird
#print axioms sumThird

end EHReflect.Resolution.Speed
