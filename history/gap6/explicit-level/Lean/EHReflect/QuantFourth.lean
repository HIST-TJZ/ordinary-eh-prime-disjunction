import EHReflect.QuantFormula

/-! Explicit constants for the fourth moment. These are the very same
cutoff estimates as in FourthGrowth and FourthEnd, with no existential
selection of the numerical constants. -/
noncomputable section
namespace EHReflect.Resolution
open Set Finset

def fourthRun (B : ℝ) : ℕ → ℝ
  | 0 => 144*B^4
  | k+1 => startCost B + 36*fourthRun B k

def fourthPeak (B : ℝ) := startCost B + 18*fourthRun B 4
def fourthRaw (B : ℝ) := 9/8*fourthPeak B + 8^4 * startCost B
def fourthPrice (B : ℝ) := 8*fourthRaw B

def explicitGrowth (k e : ℕ) (B : ℝ) : Prop :=
  let C := fourthRun B k; 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    ∀ s : ℝ, ((k:ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost k B F → ∀ m, costFour m u s F ≤ C*(1/u)^e

theorem explicit_zero (B : ℝ) : explicitGrowth 0 18 B := by
  refine ⟨by simp only [fourthRun]; positivity,?_⟩
  intro u hu hu' s hs hs' F hF m
  exact hF.trivial_four hu hu' (by simpa using hs) hs' m

theorem explicit_step {k e : ℕ} {B : ℝ} (he : 1 ≤ e) (h : explicitGrowth k (e+4) B) :
    explicitGrowth (k+1) e B := by
  let C := fourthRun B k
  obtain ⟨hC,h⟩ := h
  let D := startCost B + 36*C
  have hstart := startCost_nn B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨hD,?_⟩
  apply cutoff_induction (fun u => ∀ s : ℝ, (((k+1:ℕ):ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost (k+1) B F → ∀ m, costFour m u s F ≤ D*(1/u)^e)
  · intro u hu hu' s hs hs' F hf m
    have h₁ : 1 ≤ 1/u := (le_div_iff₀ (by linarith : 0 < u)).mpr (by linarith)
    refine (hf.start hu hu' (by push_cast at hs; linarith [Nat.cast_nonneg (α:=ℝ) k]) hs' m).trans ?_
    exact (show startCost B ≤ D by unfold D; linarith).trans
      (le_mul_of_one_le_right hD (one_le_pow₀ h₁))
  · intro u hu hu' ih s hs hs' F hf m
    have h₀ := hs
    push_cast at h₀
    have hv : 2*u < s := by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hband : bandFour m u (2*u) s F ≤ 9/8*(C*(1/u)^(e+4))*(2*u)^4 := by
      apply bandFour_le hf.profile hu (by linarith) hv hs' (by positivity)
      intro x hx j
      exact h u hu (by linarith) (s-x) (by linarith [hx.2]) (by linarith [hx.1])
        _ (hf.quotient (hu.trans hx.1)) j
    rw [costFour_cut hf.profile hu (show u ≤ 2*u by linarith) hs']
    refine (add_le_add (ih s hs hs' F hf m) hband).trans ?_
    have h₁ : (1/(2*u))^e ≤ (1/u)^e/2 := by
      rw [show 1/(2*u)=(1/u)/2 by ring,div_pow]
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) he)
    have h₂ : 9/8*(C*(1/u)^(e+4))*(2*u)^4 = 18*C*(1/u)^e := by
      rw [pow_add]; field_simp; ring
    rw [h₂]
    have h₃ := mul_le_mul_of_nonneg_left h₁ hD
    have h₄ := mul_le_mul_of_nonneg_right
      (show 36*C ≤ D by unfold D; linarith) (show 0 ≤ (1/u)^e by positivity)
    linarith only [h₃,h₄]

theorem explicit_four (B : ℝ) : explicitGrowth 4 2 B := by
  have h₁ : explicitGrowth 1 14 B := explicit_step (by decide) (explicit_zero B)
  have h₂ : explicitGrowth 2 10 B := explicit_step (by decide) h₁
  have h₃ : explicitGrowth 3 6 B := explicit_step (by decide) h₂
  exact explicit_step (by decide) h₃

theorem explicit_five (B : ℝ) :
    let D := fourthPeak B; 0 ≤ D ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → ∀ m, costFour m u s F ≤ D := by
  let C := fourthRun B 4
  obtain ⟨hC,h⟩ := explicit_four B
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
  refine ⟨hD,?_⟩
  intro u hu hu' s hs hs' F hf m
  exact (hb u hu hu' s hs hs' F hf m).trans (sub_le_self _ (by positivity))

theorem explicit_control (B : ℝ) :
    let D := fourthRaw B; 0 ≤ D ∧ ∀ F, SmoothCost 6 B F →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ m, bandFour m (v/2) v 1 F ≤ D*v^4 := by
  let C := fourthPeak B
  obtain ⟨hC,h⟩ := explicit_five B
  have hstart := startCost_nn B
  let D := 9/8*C + 8^4 * startCost B
  refine ⟨show 0 ≤ D by unfold D; positivity,?_⟩
  intro F hf v hv hv' m
  change bandFour m (v/2) v 1 F ≤ D*v^4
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

theorem explicit_fourth_rank (B : ℝ) :
    let D := fourthPrice B; 0 ≤ D ∧ ∀ F, SmoothCost 6 B F →
      ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ m,
      bandTotal m (v/2) v 1 (fun i => (i:ℝ)+1) (testFour F) ≤ D*v^4 := by
  let D := fourthRaw B
  obtain ⟨hD,h⟩ := explicit_control B
  refine ⟨show 0 ≤ 8*D by positivity,?_⟩
  change ∀ F, SmoothCost 6 B F → ∀ v : ℝ, 0 < v → v ≤ 1 → ∀ m,
    bandTotal m (v/2) v 1 (fun i => (i:ℝ)+1) (testFour F) ≤ 8*D*v^4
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

theorem priced_fourth {B : ℝ} {F : ℝ → ℝ} (h : SmoothCost 6 B F) :
    Four.FourthTest (Q F) (fourthPrice B) := by
  obtain ⟨_,hH⟩ := explicit_fourth_rank B
  exact ⟨h.profile.Qtest, fun j m => hH F h _ (Four.dy_pos m) (Four.dy_le m) j⟩

#print axioms priced_fourth
end EHReflect.Resolution
