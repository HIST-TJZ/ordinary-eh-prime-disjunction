import EHReflect.OppositeProduct

/-! On the opposite rough set the exponential moment replaces the crude pointwise bound by 4 to the maximum possible rank. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

variable {a f b τ W : ℝ} {w : Pair}

theorem roughFine (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1) (hw : τ ≤ least (last w))
    (hs : (4:ℝ)^(last w).length ≤ W) :
    third a w ≤ W*third f w := by
  have hi : square a (last w) ≤ W := by
    refine square_bound.trans ?_
    rw [← pow_mul,mul_comm,pow_mul]
    norm_num
    exact hs
  rw [third,third,marked,marked,square_rough hf (hf'.trans hτ) (hf'.trans hw)]
  split
  · have hp := pos_product w.1.2
    change 0 < (first w).prod at hp
    rw [mul_one,mul_comm W]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [mul_zero]

theorem roughHigh (hW : 0 < W) (hw : τ ≤ least (last w)) (hb : b ≤ least (first w))
    (hℓ : (first w).length = 3) (hp : (first w).prod ≤ 8)
    (hs : W ≤ (4:ℝ)^(last w).length) :
    third a w ≤ (384/W)*Tilt.moment τ b last first 16 w := by
  have he : w ∈ {w | τ ≤ least (last w) ∧ b ≤ least (first w)} := ⟨hw,hb⟩
  refine (thirdLarge hℓ hp).trans ?_
  rw [Tilt.moment,indicator_of_mem he,div_mul_eq_mul_div,le_div_iff₀ hW]
  push_cast
  calc
    _ ≤ 384*4^(last w).length * (4:ℝ)^(last w).length :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [mul_assoc,← mul_pow]; norm_num

theorem splitThird (hf : 0 < f) (hf' : f ≤ τ) (hτ : τ ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hW : 0 < W)
    (h₁ : |(first w).sum-1| ≤ 1) :
    third a w ≤ (tiny τ).indicator (third a) w + (4*b)*wide a w + W*third f w +
      (384/W)*Tilt.moment τ b last first 16 w := by
  have hx : 0 ≤ (tiny τ).indicator (third a) w := indicator_nonneg
    (fun _ _ => third_pos _ _) _
  have hy := mul_nonneg (show 0 ≤ 4*b by positivity) (wide_nn a w)
  have hz := mul_nonneg hW.le (third_pos f w)
  have hu := mul_nonneg (show 0 ≤ 384/W by positivity) (moment_nn τ b last first 16 w)
  by_cases ho : w ∈ tiny τ
  · rw [indicator_of_mem ho]
    linarith only [hy,hz,hu]
  have hw : τ ≤ least (last w) := le_of_not_gt ho
  by_cases hℓ : (first w).length = 3
  · obtain ⟨hp,hb₁⟩ := threeProd (show posList (first w) from w.1.2) hℓ
      (by linarith only [(abs_le.mp h₁).2]) hb hb'
    rcases hb₁ with h|h
    · rcases le_total ((4:ℝ)^(last w).length) W with h₂|h₂
      · exact (roughFine hf hf' hτ hw h₂).trans
          ((le_add_of_nonneg_left (add_nonneg hx hy)).trans (le_add_of_nonneg_right hu))
      · exact (roughHigh hW hw h hℓ hp h₂).trans
          (le_add_of_nonneg_left (add_nonneg (add_nonneg hx hy) hz))
    · exact (thirdSmall h).trans (((le_add_of_nonneg_left hx).trans
        (le_add_of_nonneg_right hz)).trans (le_add_of_nonneg_right hu))
  have he : third a w = 0 := by
    rw [third,marked,if_neg (show (first w).length ≠ 2+1 from hℓ)]
  rw [he]
  exact add_nonneg (add_nonneg (add_nonneg hx hy) hz) hu

#print axioms roughHigh
#print axioms splitThird

end EHReflect.Resolution.Opposite
