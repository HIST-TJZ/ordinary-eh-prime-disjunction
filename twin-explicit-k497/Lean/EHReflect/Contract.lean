import Mathlib.NumberTheory.VonMangoldt
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
This specification imports only mathlib. Neither the proof nor local
project notation is available to the elaborator in this file.
-/
namespace StandardProblem
open Finset

def GapOrSums : Prop :=
    (∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p+2)) ∨
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N) ∨
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N+2))

def CentralPair : Prop :=
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) → ∃ n : ℕ,
      N ≤ 3*n ∧ 3*n ≤ 2*N ∧
      ((Nat.Prime n ∧ Nat.Prime (N-n)) ∨
       (Nat.Prime n ∧ Nat.Prime (N+2-n)) ∨
       (Nat.Prime (N-n) ∧ Nat.Prime (N+2-n)))

def ThetaEH : Prop :=
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if Nat.Prime p ∧ p % q = a then Real.log p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A

def PsiEH : Prop :=
    ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if p % q = a then ArithmeticFunction.vonMangoldt p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A

end StandardProblem
