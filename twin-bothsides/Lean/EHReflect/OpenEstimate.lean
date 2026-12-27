import EHReflect.OpenTest

/-! A full-EH estimate for the opened sum, prior to discarding the
exceptional integers. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened

def cost (δ : ℝ) (k X : ℕ) := payCost δ (k+5) X (totalCost k X)

theorem costRapid (he : OrdinaryEH) (δ : ℝ) (k : ℕ) : Rapid (cost δ k) :=
  payRapid he (total_slow k) _ _

variable {o : Mode} {δ M : ℝ} {X m k : ℕ} {K : Finset ℕ} {J : Test}

theorem cost_nn (δ : ℝ) (k X : ℕ) : 0 ≤ cost δ k X :=
  add_nonneg (Mode.modelCost_nn _ _ _) (drop_nn X
    (expansion_bound (empty_subset (insert 1 (primes X))) k).nonneg)

structure ShortTest (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) (δ M : ℝ) : Prop where
  set : K ⊆ insert 1 (primes X)
  nn : 0 ≤ M
  bound : ∀ z ∈ (expansion X k K).idx, |J.coeff X z| ≤ M
  support : ∀ m, (expansion X k K).Fits o X m δ (J.coeff X)

theorem ShortTest.open_cost (t : J.ShortTest o X k K δ M) (h : o.Room X m δ) :
    |J.opened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (cost δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare (expansion_valid t.set k) h
    (assigned X k m K J.side) t.nn t.bound (t.support m)

open Filter in
theorem opened_estimate (he : OrdinaryEH) (ho : o.Allowed) (hδ : 0 < δ) (k : ℕ) :
    Rapid (cost δ k) ∧ ∀ᶠ X in atTop, GoodBase (X) →
      ∀ (m : ℕ), m ∈ o.multipliers X → ∀ (J : Test) (K : Finset ℕ) (M : ℝ),
      J.ShortTest o X k K δ M →
      |J.opened o X m k K - normalVolume X m * J.main X k K| ≤
        M * (cost δ k X * (X/m)) :=
  ⟨costRapid he δ k,(ho.room hδ).mono fun _ hr hX m hm _ _ _ t => t.open_cost (hr hX m hm)⟩

#print axioms opened_estimate
end EHReflect.Arithmetic.Test
