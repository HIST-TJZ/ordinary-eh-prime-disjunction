import EHReflect.RealLevel

/-! Public-facing statements in the standard library vocabulary.
They contain no project definitions in their types. -/
namespace EHReflect
open Filter Finset

theorem eventually_good (he : OrdinaryEH) : ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hn
  have hh : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hn (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS bad using hh
  let u := Ultrafilter.of (atTop : Filter ℕ)
  have htop : Tendsto S u atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  exact Arithmetic.no_bad_from_power he htop bad (Arithmetic.real_powers he htop
    (Eventually.of_forall fun i => (bad i).1))

theorem central_pair (he : OrdinaryEH) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) → ∃ n : ℕ,
      N ≤ 3*n ∧ 3*n ≤ 2*N ∧
      ((Nat.Prime n ∧ Nat.Prime (N-n)) ∨
       (Nat.Prime n ∧ Nat.Prime (N+2-n)) ∨
       (Nat.Prime (N-n) ∧ Nat.Prime (N+2-n))) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (eventually_good he)
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩

theorem explicit_prime_disjunction
    (he : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if Nat.Prime p ∧ p % q = a then Real.log p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A) :
    (∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ Nat.Prime p ∧ Nat.Prime (p+2)) ∨
    (∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) →
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N) ∨
      (∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N+2)) :=
  prime_disjunction (ordinary_iff_real.mpr he)

theorem explicit_central_pair
    (he : ∀ θ : ℝ, 0 < θ → θ < 1 → ∀ A : ℕ,
      ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      (∑ q ∈ (Icc 1 X).filter (fun q : ℕ => (q:ℝ) ≤ (X:ℝ)^θ),
        (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a =>
          if a < q then
            if Nat.Coprime a q then
              |(∑ p ∈ range (X+1), if Nat.Prime p ∧ p % q = a then Real.log p else 0)
                - (X:ℝ) / (Nat.totient q:ℝ)|
            else 0
          else 0)) ≤ C * X / (Real.log X)^A) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 0 ∨ N % 6 = 4) → ∃ n : ℕ,
      N ≤ 3*n ∧ 3*n ≤ 2*N ∧
      ((Nat.Prime n ∧ Nat.Prime (N-n)) ∨
       (Nat.Prime n ∧ Nat.Prime (N+2-n)) ∨
       (Nat.Prime (N-n) ∧ Nat.Prime (N+2-n))) :=
  central_pair (ordinary_iff_real.mpr he)

#print axioms eventually_good
#print axioms explicit_prime_disjunction
#print axioms explicit_central_pair
#check explicit_prime_disjunction
end EHReflect
