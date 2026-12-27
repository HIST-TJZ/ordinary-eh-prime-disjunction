import EHReflect.Statement
import EHReflect.Differences
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Passage from the actual divisors of a squarefree number to its real log-parts. -/
noncomputable section
namespace EHReflect
open Finset

variable {α : Type*} [DecidableEq α]

theorem diff_finset (s : Finset α) (g : α → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    diff (s.toList.map g) f x =
      ∑ u ∈ s.powerset, (-1:ℝ)^u.card * f (x+∑ a ∈ u, g a) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a s ha ih =>
    rw [diff_perm ((Finset.toList_insert ha).map g), List.map_cons, diff_cons,
      ih, ih, Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro t ht
    have h : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    rw [card_insert_of_not_mem h, sum_insert h, pow_succ]
    rw [show x + (g a + ∑ i ∈ t, g i) = x + g a + ∑ i ∈ t, g i by ring]
    ring

theorem sum_mapped_toList (s : Finset α) (g : α → ℝ) :
    (s.toList.map g).sum = ∑ a ∈ s, g a := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [((Finset.toList_insert ha).map g).sum_eq, List.map_cons, List.sum_cons,
      ih, sum_insert ha]

def part (L : ℝ) (n : ℕ) : ℝ := Real.log n / L
def parts (L : ℝ) (n : ℕ) : List ℝ := n.primeFactors.toList.map (part L)
def sieve (L : ℝ) (f : ℝ → ℝ) (n : ℕ) : ℝ := Q f (parts L n)

theorem part_product (L : ℝ) (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
    part L (∏ p ∈ s, p) = ∑ p ∈ s, part L p := by
  unfold part
  rw [Nat.cast_prod, Real.log_prod]
  · simp only [div_eq_mul_inv, Finset.sum_mul]
  · intro p hp
    exact_mod_cast (hs p hp).ne_zero

theorem parts_sum (L : ℝ) {n : ℕ} (hn : Squarefree n) :
    (parts L n).sum = part L n := by
  unfold parts
  rw [sum_mapped_toList, ← part_product L n.primeFactors (fun _ hp =>
    Nat.prime_of_mem_primeFactors hp), Nat.prod_primeFactors_of_squarefree hn]

theorem normalized_parts_sum {n : ℕ} (hn : Squarefree n) (h : 1 < n) :
    (parts (Real.log n) n).sum = 1 := by
  rw [parts_sum _ hn]
  exact div_self (Real.log_pos (by exact_mod_cast h)).ne'

theorem sieve_expansion (L : ℝ) (f : ℝ → ℝ) (n : ℕ) :
    sieve L f n = ∑ u ∈ n.primeFactors.powerset,
      (-1:ℝ)^u.card * f (part L (∏ p ∈ u,p)) := by
  unfold sieve Q parts
  rw [diff_finset]
  apply Finset.sum_congr rfl
  intro u hu
  rw [zero_add, part_product L u]
  intro p hp
  exact Nat.prime_of_mem_primeFactors (mem_powerset.mp hu hp)

theorem prime_parts_length (L : ℝ) (n : ℕ) :
    (parts L n).length = n.primeFactors.card := by simp [parts]

theorem squarefree_rank_one {n : ℕ} (hn : Squarefree n) :
    n.primeFactors.card = 1 ↔ n.Prime := by
  constructor
  · intro h
    obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp]; simp : p ∈ n.primeFactors)
    have he := Nat.prod_primeFactors_of_squarefree hn
    rw [hp, Finset.prod_singleton] at he
    exact he ▸ hprime
  · intro h
    rw [h.primeFactors, card_singleton]

theorem sieve_half_prime {n : ℕ} (hn : Squarefree n) (h : 1 < n)
    (ho : Odd n.primeFactors.card) :
    sieve (Real.log n) half n = if n.Prime then (1:ℝ)/2 else 0 := by
  unfold sieve
  rw [Q_half_odd _ (normalized_parts_sum hn h) (by rw [prime_parts_length]; exact ho),
    prime_parts_length]
  simp only [squarefree_rank_one hn]

theorem sieve_completion (L h : ℝ) (hh : h ≠ 0) (j : ℕ) (χ : ℝ → ℝ)
    {n : ℕ} (hs : Squarefree n) :
    sieve L (complete j (part L n)) n - sieve L (shortPart j (part L n) h χ) n =
      (-1:ℝ)^n.primeFactors.card * (h^j * sieve L (fun v => (v/h)^j * χ (v/h)) n) := by
  have h₁ := completion_exact (parts L n) j h hh χ
  rw [prime_parts_length, parts_sum _ hs] at h₁
  exact h₁

theorem bad_sieve_half {X n : ℕ} (h : Bad X) (hc : Central X n)
    (hX : 6 ≤ X)
    (hA : Squarefree (X-n)) (hC : Squarefree (X+2-n))
    (oA : Odd (X-n).primeFactors.card) (oC : Odd (X+2-n).primeFactors.card) :
    sieve (Real.log (X-n : ℕ)) half (X-n) *
      sieve (Real.log (X+2-n : ℕ)) half (X+2-n) = 0 := by
  unfold Central at hc
  rw [sieve_half_prime hA (by omega) oA, sieve_half_prime hC (by omega) oC]
  by_cases h₁ : (X-n).Prime
  · rw [if_neg (fun h₂ => bad_noAC h hc ⟨h₁,h₂⟩), mul_zero]
  · rw [if_neg h₁, zero_mul]

#print axioms sieve_expansion
#print axioms sieve_completion
#print axioms sieve_half_prime
#print axioms bad_sieve_half
end EHReflect
