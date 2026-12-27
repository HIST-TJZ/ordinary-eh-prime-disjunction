import EHReflect.RealPowers

/-! The ordinary log-prime Elliott--Halberstam hypothesis, at all
fixed levels tending to one, implies the global disjunction. -/
namespace EHReflect
open Filter

theorem reflection_from_EH (he : OrdinaryEH) : GapTwo ∨ AdjacentGoldbach :=
  Arithmetic.conclusion_from_powers he
    (fun _ _ hS hX => Arithmetic.real_powers he hS hX)

theorem prime_disjunction (he : OrdinaryEH) :
    (∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p+2)) ∨
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N) ∨
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N+2)) :=
  reflection_from_EH he

#print axioms reflection_from_EH
#print axioms prime_disjunction
end EHReflect
