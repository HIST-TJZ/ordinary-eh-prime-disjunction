import EHReflect.FourthGrowth

/-! Uniform control after five derivative steps. A sixth step gives
a fourth power of the band width. -/
noncomputable section
namespace EHReflect
open Set Finset

theorem growth_four (B : ℝ) : growth 4 2 B := by
  have h₁ : growth 1 14 B := growth_step (by decide) (growth_zero B)
  have h₂ : growth 2 10 B := growth_step (by decide) h₁
  have h₃ : growth 3 6 B := growth_step (by decide) h₂
  exact growth_step (by decide) h₃

theorem growth_five (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → ∀ m, costFour m u s F ≤ D := by
  obtain ⟨C,hC,h⟩ := growth_four B
  let D := startCost B + 18*C
  have hstart := startCost_nn B
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → ∀ m, costFour m u s F ≤ D - 18*C*u := by
    apply cutoff_induction (fun u => ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → ∀ m, costFour m u s F ≤ D - 18*C*u)
    · intro u hu hu' s hs hs' F hf m
      refine (hf.start hu hu' (by linarith) hs' m).trans ?_
      unfold D
      nlinarith
    · intro u hu hu' ih s hs hs' F hf m
      have hband : bandFour m u (2*u) s F ≤ 9/8*(C*(1/u)^2)*(2*u)^4 := by
        apply bandFour_le hf.profile hu (by linarith) (by linarith) hs' (by positivity)
        intro x hx j
        exact h u hu (by linarith) (s-x) (by norm_num; linarith [hx.2]) (by linarith [hx.1])
          _ (hf.quotient (hu.trans hx.1)) j
      rw [costFour_cut hf.profile hu (show u ≤ 2*u by linarith) hs']
      refine (add_le_add (ih s hs hs' F hf m) hband).trans ?_
      have he : 9/8*(C*(1/u)^2)*(2*u)^4 = 18*C*u^2 := by field_simp; ring
      rw [he]
      have hp := mul_le_mul_of_nonneg_left (show u^2 ≤ u by nlinarith) hC
      linarith only [hp]
  refine ⟨D,hD,?_⟩
  intro u hu hu' s hs hs' F hf m
  exact (hb u hu hu' s hs hs' F hf m).trans (sub_le_self _ (by positivity))

theorem fourth_control (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F, SmoothCost 6 B F →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ m, bandFour m (v/2) v 1 F ≤ D*v^4 := by
  obtain ⟨C,hC,h⟩ := growth_five B
  have hstart := startCost_nn B
  let D := 9/8*C + 8^4 * startCost B
  refine ⟨D,by unfold D; positivity,?_⟩
  intro F hf v hv hv' m
  rcases le_total v (1/8) with ha|ha
  · have hn : bandFour m (v/2) v 1 F ≤ 9/8*C*v^4 := by
      apply bandFour_le hf.profile (by positivity) (by linarith) (by linarith) le_rfl hC
      intro x hx j
      exact h _ (by positivity) (by linarith) (1-x) (by linarith [hx.2]) (by linarith [hx.1])
        _ (hf.quotient (by linarith [hx.1])) j
    exact hn.trans (mul_le_mul_of_nonneg_right (by unfold D; linarith) (by positivity))
  · have h₁ : bandFour m (v/2) v 1 F ≤ costFour m (v/2) 1 F :=
      bandTotal_le (by positivity) le_rfl tilt_four_nn hf.profile.four (testFour_nn _) m
    have h₂ := hf.start (by linarith : 1/16 ≤ v/2) (by linarith)
      (by norm_num : (1:ℝ)/8 ≤ 1) le_rfl m
    have hp := one_le_pow₀ (by linarith : 1 ≤ 8*v) (n:=4)
    have ht := mul_le_mul_of_nonneg_left hp hstart
    unfold D
    have hn := mul_nonneg hC (show 0 ≤ v^4 by positivity)
    linarith only [h₁,h₂,ht,hn]

theorem tilt_four_rank (i : ℕ) : ((i:ℝ)+1) ≤ 8 * rankTilt (9/8) i := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/8) (i+1)
  rw [show (1:ℝ)+1/8=9/8 by norm_num,Nat.cast_succ] at h
  unfold rankTilt
  linarith

theorem fourth_rank (B : ℝ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ F, SmoothCost 6 B F →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ m,
      bandTotal m (v/2) v 1 (fun i => (i:ℝ)+1) (testFour F) ≤ D*v^4 := by
  obtain ⟨D,hD,h⟩ := fourth_control B
  refine ⟨8*D,by positivity,?_⟩
  intro F hf v hv hv' m
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h F hf v hv hv' m) (by norm_num : (0:ℝ) ≤ 8))
  unfold bandFour bandTotal rankTotal
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right (tilt_four_rank i)
  apply natInt_pos (by positivity)
  intro l
  by_cases hl : l ∈ small v
  · rw [indicator_of_mem hl]; exact testFour_nn _ _
  · rw [indicator_of_not_mem hl]

#print axioms fourth_rank
end EHReflect
