import EHReflect.FourthBase
import Mathlib.Analysis.SpecificLimits.Basic

/-! All positive cutoffs, with constants independent of the rank bound. -/
noncomputable section
namespace EHReflect
open Filter Set

theorem cutoff_induction (P : ℝ → Prop)
    (base : ∀ u, 1/16 ≤ u → u ≤ 1 → P u)
    (step : ∀ u, 0 < u → u ≤ 1/16 → P (2*u) → P u) :
    ∀ u, 0 < u → u ≤ 1 → P u := by
  have aux : ∀ n : ℕ, ∀ u : ℝ, 0 < u → u ≤ 1 → (1/2:ℝ)^n ≤ u → P u := by
    intro n
    induction n with
    | zero =>
      intro u _ h₁ h₂
      rw [pow_zero] at h₂
      exact base u (by linarith) h₁
    | succ n ih =>
      intro u hu h₁ h₂
      rcases le_total (1/16) u with ha|ha
      · exact base u ha h₁
      rw [pow_succ] at h₂
      exact step u hu ha (ih _ (by positivity) (by linarith) (by linarith))
  intro u hu h₁
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually (gt_mem_nhds hu)).exists
  exact aux n u hu h₁ hn.le

def growth (k e : ℕ) (B : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ u : ℝ, 0 < u → u ≤ 1 →
    ∀ s : ℝ, ((k:ℝ)+1)/8 ≤ s → s ≤ 1 →
    ∀ F, SmoothCost k B F → ∀ m, costFour m u s F ≤ C*(1/u)^e

def startCost (B : ℝ) := 144 * B^4 * 16^18

theorem startCost_nn (B : ℝ) : 0 ≤ startCost B := by unfold startCost; positivity

theorem SmoothCost.start {k : ℕ} {F : ℝ → ℝ} {B u s : ℝ} (hf : SmoothCost k B F)
    (hu : 1/16 ≤ u) (hu' : u ≤ 1) (hs : 1/8 ≤ s) (hs' : s ≤ 1) (m : ℕ) :
    costFour m u s F ≤ startCost B := by
  have h : 0 < u := by linarith
  have hinv : 1/u ≤ 16 := (div_le_iff₀ h).mpr (by linarith)
  exact (hf.trivial_four h hu' hs hs' m).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 18) (by positivity))

theorem growth_zero (B : ℝ) : growth 0 18 B := by
  refine ⟨144*B^4,by positivity,?_⟩
  intro u hu hu' s hs hs' F hF m
  exact hF.trivial_four hu hu' (by simpa using hs) hs' m

theorem growth_step {k e : ℕ} {B : ℝ} (he : 1 ≤ e) (h : growth k (e+4) B) :
    growth (k+1) e B := by
  obtain ⟨C,hC,h⟩ := h
  let D := startCost B + 36*C
  have hstart := startCost_nn B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨D,hD,?_⟩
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

#print axioms growth_step
end EHReflect
