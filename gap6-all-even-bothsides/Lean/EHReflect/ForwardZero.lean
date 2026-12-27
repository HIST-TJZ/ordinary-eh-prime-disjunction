import EHReflect.CrossScale
import EHReflect.ProductMom

/-! Precise order of passage to the vanishing forward third rank and
then to vanishing even ranks on the switched side. -/
noncomputable section
namespace EHReflect.Path
open MeasureTheory Filter Set Finset Moments Moments.Completion
open scoped Topology

theorem tendsto_rad_bound {F : ℕ → ℝ} (C : ℝ)
    (h : ∀ᶠ m in atTop, |F m| ≤ C*rad m) : Tendsto F atTop (𝓝 0) := by
  have he : Tendsto (fun m => C*rad m) atTop (𝓝 0) := by simpa using rad_zero.const_mul C
  have hl : Tendsto (fun m => -(C*rad m)) atTop (𝓝 0) := by simpa using he.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl he
    (h.mono fun _ hm => (abs_le.mp hm).1) (h.mono fun _ hm => (abs_le.mp hm).2)

variable {A : ℝ} {M : ℕ → ℝ} {a c : ℕ → Parts → ℝ}

theorem odd_product_zero (hA : 0 ≤ A)
    (ha : ∀ᶠ m in atTop, Completion (a m) (M m) (width m) 0 A ∧ a m [1] = 0)
    (n : ℕ) (hn : Odd (n+1)) :
    Tendsto (fun m => productMass (a m) n) atTop (𝓝 0) := by
  apply moment_tends_zero
  apply tendsto_rad_bound (16*(grade (ones (n+1)):ℝ)^4*budget A)
  filter_upwards [ha,eventually_ge_atTop 2] with m h hm
  exact forward_odd hm hA h.1 h.2 (by simp) (ones_pos _) (by simpa using hn)

theorem even_product_zero (hA : 0 ≤ A)
    (ha : ∀ᶠ m in atTop,
      Completion (a m) (M m) (width m) 0 A ∧
      (∀ᵐ t ∂simplex 2 1, a m t = 0) ∧
      c m [1]*switchWindow (band m) = switchMoment (a m) (band m) ∧
      Completion (c m) (M m) (width m) (2*band m) A)
    (n : ℕ) (hn : Even (n+1)) :
    Tendsto (fun m => productMass (c m) n) atTop (𝓝 0) := by
  apply moment_tends_zero
  apply tendsto_rad_bound ((16*(grade (ones (n+1)):ℝ)^4+2500)*budget A)
  filter_upwards [ha,eventually_ge_atTop 2] with m h hm
  exact switched_even hm hA h.1 h.2.1 h.2.2.1 h.2.2.2 (by simp) (ones_pos _) (by simpa using hn)

theorem forward_third_zero {α β : Type*} {L : Filter α} [L.NeBot]
    {T : α → Finset β} {p : α → β → ℝ} {W : ℕ → α → β → ℝ} {j : ℕ}
    (hA : 0 ≤ A) (hj : Completion (a j) (M j) (width j) 0 A)
    (ha : ∀ᶠ m in atTop, Completion (a m) (M m) (width m) 0 A ∧ a m [1] = 0)
    (hp : ∀ᶠ x in L, ∀ y ∈ T x, 0 ≤ p x y)
    (hw : ∀ k, ∀ᶠ x in L, ∀ y ∈ T x, 0 ≤ W k x y)
    (h₁ : Tendsto (rowSum T p W j) L (𝓝 (productMass (a j) 2)))
    (h₂ : ∀ᶠ k in atTop, Tendsto (rowSum T p W k) L (𝓝 (productMass (a k) 2)))
    (ht : ∀ ε : ℝ, 0 < ε → ∃ (B : ℝ) (bad : α → β → Prop) (_ : ∀ x, DecidablePred (bad x)),
      0 ≤ B ∧
      (∀ᶠ x in L, (∑ y ∈ T x, if bad x y then p x y * W j x y else 0) ≤ ε ∧
           ∀ y ∈ T x, ¬bad x y → W j x y ≤ B) ∧
      (∀ᶠ k in atTop, ∀ᶠ x in L, ∀ y ∈ T x, ¬bad x y → W k x y = 1)) :
    ∀ᵐ t ∂simplex 2 1, a j t = 0 := by
  apply product_detects hj.basic hj.positive
  exact fixed_zero_from_rows (M:=fun m => productMass (a m) 2) (odd_product_zero hA ha 2 ⟨1,rfl⟩) hp hw h₁ h₂ ht

#print axioms forward_third_zero
#print axioms even_product_zero
end EHReflect.Path
