import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! The comparison between two roughness scales is made on the same finite rows.
The cutoff is chosen before the finer square weight. -/
noncomputable section
namespace EHReflect
open Filter Finset
open scoped Topology

theorem fixed_zero_of_cutoffs {α : Type*} {L : Filter α} [L.NeBot]
    {M : ℕ → ℝ} {S : ℕ → α → ℝ} {j : ℕ}
    (hM : Tendsto M atTop (𝓝 0)) (h₀ : 0 ≤ M j)
    (h₁ : Tendsto (S j) L (𝓝 (M j))) (h₂ : ∀ᶠ k in atTop, Tendsto (S k) L (𝓝 (M k)))
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ᶠ k in atTop,
      ∀ᶠ x in L, S j x ≤ ε + B*S k x) : M j = 0 := by
  apply le_antisymm _ h₀
  by_contra! hp
  obtain ⟨B,hB⟩ := h (M j/2) (half_pos hp)
  have he : ∀ᶠ k in atTop, M j ≤ M j/2 + B*M k := by
    filter_upwards [h₂,hB] with k hk he
    exact le_of_tendsto_of_tendsto h₁ ((hk.const_mul B).const_add _) he
  have hf := ge_of_tendsto ((hM.const_mul B).const_add (M j/2)) he
  linarith

variable {α β : Type*} {L : Filter α} [L.NeBot]

def rowSum (T : α → Finset β) (p : α → β → ℝ) (W : ℕ → α → β → ℝ) (k : ℕ) (x : α) :=
  ∑ y ∈ T x, p x y * W k x y

theorem same_row_bounds {T : Finset β} {p F G : β → ℝ} {A : β → Prop} [DecidablePred A]
    {B ε : ℝ} (hB : 0 ≤ B)
    (hp : ∀ y ∈ T, 0 ≤ p y) (hG : ∀ y ∈ T, 0 ≤ G y)
    (hF : ∀ y ∈ T, ¬ A y → F y ≤ B)
    (he : ∀ y ∈ T, ¬ A y → G y = 1)
    (hsmall : (∑ y ∈ T, if A y then p y * F y else 0) ≤ ε) :
    (∑ y ∈ T, p y * F y) ≤ ε + B * ∑ y ∈ T, p y * G y := by
  refine le_trans ?_ (add_le_add hsmall le_rfl)
  rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro y hy
  by_cases hh : A y
  · rw [if_pos hh]
    exact le_add_of_nonneg_right (mul_nonneg hB (mul_nonneg (hp y hy) (hG y hy)))
  · rw [if_neg hh,he y hy hh,zero_add,mul_one,mul_comm B]
    exact mul_le_mul_of_nonneg_left (hF y hy hh) (hp y hy)

theorem fixed_zero_from_rows {M : ℕ → ℝ} {T : α → Finset β} {p : α → β → ℝ}
    {W : ℕ → α → β → ℝ} {j : ℕ} (hM : Tendsto M atTop (𝓝 0))
    (hp : ∀ᶠ x in L, ∀ y ∈ T x, 0 ≤ p x y)
    (hw : ∀ k, ∀ᶠ x in L, ∀ y ∈ T x, 0 ≤ W k x y)
    (h₁ : Tendsto (rowSum T p W j) L (𝓝 (M j)))
    (h₂ : ∀ᶠ k in atTop, Tendsto (rowSum T p W k) L (𝓝 (M k)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ (B : ℝ) (bad : α → β → Prop) (_ : ∀ x, DecidablePred (bad x)),
      0 ≤ B ∧
      (∀ᶠ x in L, (∑ y ∈ T x, if bad x y then p x y * W j x y else 0) ≤ ε ∧
           ∀ y ∈ T x, ¬bad x y → W j x y ≤ B) ∧
      (∀ᶠ k in atTop, ∀ᶠ x in L, ∀ y ∈ T x, ¬bad x y → W k x y = 1)) :
    M j = 0 := by
  have h₀ : 0 ≤ M j := by
    apply ge_of_tendsto h₁
    filter_upwards [hp,hw j] with x hx hm
    exact sum_nonneg fun y hy => mul_nonneg (hx y hy) (hm y hy)
  apply fixed_zero_of_cutoffs hM h₀ h₁ h₂
  intro ε hε
  obtain ⟨B,bad,hdec,hB,hbad,hrough⟩ := ht ε hε
  refine ⟨B,?_⟩
  filter_upwards [hrough] with k hk
  filter_upwards [hp,hbad,hw k,hk] with x hx hy hz ht
  exact same_row_bounds (A:=bad x) hB hx hz hy.2 ht hy.1

#print axioms fixed_zero_from_rows
end EHReflect
