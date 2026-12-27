import EHReflect.PsiLevels

/-! The same theorem from ordinary EH for the standard
von Mangoldt function, with the sole assumption expanded in full. -/
namespace EHReflect
open Finset

def MangoldtEH : Prop := ∀ θ : ℝ, 0 < θ → θ < 1 → Psi.Level Psi.psiAP θ

theorem ordinary_iff_mangoldt : OrdinaryEH ↔ MangoldtEH := by
  rw [ordinary_iff_real]
  exact ⟨fun h θ h₁ h₂ => (Psi.level_iff h₂).mp (h θ h₁ h₂),
    fun h θ h₁ h₂ => (Psi.level_iff h₂).mpr (h θ h₁ h₂)⟩

theorem mangoldt_prime_disjunction
    (he : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if p % q = a then ArithmeticFunction.vonMangoldt p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A) :
    (∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p+2)) ∨
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N) ∨
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N+2)) :=
  prime_disjunction (ordinary_iff_mangoldt.mpr he)

theorem mangoldt_central_pair
    (he : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if p % q = a then ArithmeticFunction.vonMangoldt p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) → ∃ n : ℕ,
      N ≤ 3*n ∧ 3*n ≤ 2*N ∧
      ((Nat.Prime n ∧ Nat.Prime (N-n)) ∨
       (Nat.Prime n ∧ Nat.Prime (N+2-n)) ∨
       (Nat.Prime (N-n) ∧ Nat.Prime (N+2-n))) :=
  central_pair (ordinary_iff_mangoldt.mpr he)

#print axioms ordinary_iff_mangoldt
#print axioms mangoldt_prime_disjunction
#print axioms mangoldt_central_pair
#check mangoldt_prime_disjunction
end EHReflect
