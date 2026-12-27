import EHReflect.SupportBand

/-! Iterate the relative cutoff five times. The factor 1/f persists unchanged through the recurrence. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

def Growth (k e : ℕ) (B f : ℝ) : Prop :=
  let C := fourthRun B k * (1/f); 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    ∀ s : ℝ, ((k:ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost k B F → Ends F → ∀ m, cost m u f s F ≤ C*(1/u)^e

variable {f : ℝ} (hf : 0 < f) (hf' : f ≤ 1)
include hf hf'

theorem initial (B : ℝ) : Growth 0 18 B f := by
  refine ⟨by simp only [fourthRun]; positivity,?_⟩
  intro u hu hu' s hs hs' F hF hend m
  exact rough hu hu' hf hf' (by simpa using hs) hs' hF hend m

theorem advance {k e : ℕ} {B : ℝ} (he : 1 ≤ e) (h : Growth k (e+4) B f) :
    Growth (k+1) e B f := by
  let C := fourthRun B k * (1/f)
  obtain ⟨hC,h⟩ := h
  change 0 ≤ C at hC
  let D := startCost B * (1/f) + 36*C
  have hstart := mul_nonneg (startCost_nn B) (one_div_nonneg.mpr hf.le)
  have hD : 0 ≤ D := by unfold D; positivity
  have heq : fourthRun B (k+1)*(1/f) = D := by rw [fourthRun];unfold D C;ring
  unfold Growth
  rw [heq]
  refine ⟨hD,?_⟩
  apply cutoff_induction (fun u => ∀ s : ℝ, (((k+1:ℕ):ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost (k+1) B F → Ends F → ∀ m, cost m u f s F ≤ D*(1/u)^e)
  · intro u hu hu' s hs hs' F hF hend m
    have h₁ : 1 ≤ 1/u := (le_div_iff₀ (by linarith : 0 < u)).mpr (by linarith)
    refine (start hu hu' hf hf' (by push_cast at hs; linarith [Nat.cast_nonneg (α:=ℝ) k]) hs' hF hend m).trans ?_
    exact (show startCost B*(1/f) ≤ D by unfold D; linarith).trans
      (le_mul_of_one_le_right hD (one_le_pow₀ h₁))
  · intro u hu hu' ih s hs hs' F hF hend m
    have h₀ := hs
    push_cast at h₀
    have hv : f*(2*u) < s := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
    have hband : band m u (2*u) f s F ≤ 9/8*(C*(1/u)^(e+4))*(2*u)^4 := by
      apply Support.estimate hF.profile hf hu (by linarith) hv hs' (by positivity)
      intro x hx j
      have hvx : x ≤ 2*u := hx.2.trans (mul_le_of_le_one_left (by positivity) hf')
      have hxx := (mul_pos hf hu).trans hx.1
      have hxy := div_pos hxx hf
      exact h u hu (by linarith) (s-x) (by linarith [hvx]) (by linarith [hxx])
        _ (hF.quotient hxy) (step_ends hend hxy) j
    rw [Support.cut hu (show u ≤ 2*u by linarith) hf hs' hF.profile]
    refine (add_le_add (ih s hs hs' F hF hend m) hband).trans ?_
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

theorem fourth (B : ℝ) : Growth 4 2 B f := by
  have h₁ : Growth 1 14 B f := advance hf hf' (by decide) (initial hf hf' B)
  have h₂ : Growth 2 10 B f := advance hf hf' (by decide) h₁
  have h₃ : Growth 3 6 B f := advance hf hf' (by decide) h₂
  exact advance hf hf' (by decide) h₃

theorem fifth (B : ℝ) :
    let D := fourthPeak B*(1/f); 0 ≤ D ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
      ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D := by
  let C := fourthRun B 4 * (1/f)
  obtain ⟨hC,h⟩ := fourth hf hf' B
  change 0 ≤ C at hC
  let D := startCost B * (1/f) + 18*C
  have hstart := mul_nonneg (startCost_nn B) (one_div_nonneg.mpr hf.le)
  have hD : 0 ≤ D := by unfold D; positivity
  have hb : ∀ u : ℝ, 0 < u → u ≤ 1 → ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D - 18*C*u := by
    apply cutoff_induction (fun u => ∀ s : ℝ, 3/4 ≤ s → s ≤ 1 →
      ∀ F, SmoothCost 5 B F → Ends F → ∀ m, cost m u f s F ≤ D - 18*C*u)
    · intro u hu hu' s hs hs' F hF hend m
      refine (start hu hu' hf hf' (by linarith) hs' hF hend m).trans ?_
      unfold D
      nlinarith
    · intro u hu hu' ih s hs hs' F hF hend m
      have hband : band m u (2*u) f s F ≤ 9/8*(C*(1/u)^2)*(2*u)^4 := by
        apply Support.estimate hF.profile hf hu (by linarith) (by nlinarith) hs' (by positivity)
        intro x hx j
        have hvx : x ≤ 2*u := hx.2.trans (mul_le_of_le_one_left (by positivity) hf')
        have hxx := (mul_pos hf hu).trans hx.1
        have hxy := div_pos hxx hf
        exact h u hu (by linarith) (s-x) (by norm_num; linarith [hvx]) (by linarith [hxx])
          _ (hF.quotient hxy) (step_ends hend hxy) j
      rw [Support.cut hu (show u ≤ 2*u by linarith) hf hs' hF.profile]
      refine (add_le_add (ih s hs hs' F hF hend m) hband).trans ?_
      have he : 9/8*(C*(1/u)^2)*(2*u)^4 = 18*C*u^2 := by field_simp; ring
      rw [he]
      have hp := mul_le_mul_of_nonneg_left (show u^2 ≤ u by nlinarith) hC
      linarith only [hp]
  have heq : fourthPeak B*(1/f) = D := by unfold fourthPeak D C; ring
  rw [heq]
  refine ⟨hD,?_⟩
  intro u hu hu' s hs hs' F hF hend m
  exact (hb u hu hu' s hs hs' F hF hend m).trans (sub_le_self _ (by positivity))

#print axioms initial
#print axioms advance
#print axioms fifth

end EHReflect.Resolution.Support
