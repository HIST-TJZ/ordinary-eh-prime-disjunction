import EHReflect.Contract

/-! Independent standard vocabulary for a single, fixed exponent.
This file imports only the mathematical specification in Contract. -/
namespace StandardProblem
open Finset

def ThetaAt (θ : ℝ) : Prop :=
    ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if Nat.Prime p ∧ p % q = a then Real.log p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A

def PsiAt (θ : ℝ) : Prop :=
    ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if p % q = a then ArithmeticFunction.vonMangoldt p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A

def FixedResult (t : ℝ) : Prop :=
  0 < t ∧ t < 1 ∧ ∀ θ : ℝ, t ≤ θ → θ < 1 →
    (ThetaAt θ ∨ PsiAt θ) → CentralPair ∧ GapOrSums

end StandardProblem
