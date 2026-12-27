import EHReflect.Statement
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.GCDMonoid.Basic

/-!
Elementary bounds for the number of labelled modulus representations.
No distribution hypothesis is used in this file.
-/
noncomputable section
namespace EHReflect

open Finset

def tau (n : ℕ) : ℝ := n.divisors.card
def logOne (n : ℕ) : ℝ := 1 + Real.log n

theorem logOne_ge (n : ℕ) : 1 ≤ logOne n := by
  unfold logOne
  exact le_add_of_nonneg_right (Real.log_natCast_nonneg n)

theorem tau_nn (n : ℕ) : 0 ≤ tau n := by unfold tau; positivity

theorem tau_ge {n : ℕ} (hn : n ≠ 0) : 1 ≤ tau n := by
  unfold tau
  exact_mod_cast (Finset.one_le_card.mpr ⟨1, Nat.one_mem_divisors.mpr hn⟩)

theorem tau_mul (m n : ℕ) : tau (m*n) ≤ tau m * tau n := by
  have hsub : (m*n).divisors ⊆
      (m.divisors ×ˢ n.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hd
    obtain ⟨a,b,ha,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    exact mem_image.mpr ⟨(a,b),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨ha,left_ne_zero_of_mul hne⟩,
       Nat.mem_divisors.mpr ⟨hb,right_ne_zero_of_mul hne⟩⟩,rfl⟩
  have h := (card_le_card hsub).trans card_image_le
  rw [card_product] at h
  unfold tau
  exact_mod_cast h

theorem primes_subsets_le_divisors {n : ℕ} (hn : n ≠ 0) :
    2^n.primeFactors.card ≤ n.divisors.card := by
  rw [← card_powerset]
  have eq : ∀ s ∈ n.primeFactors.powerset, (∏ p ∈ s, p).primeFactors = s := by
    intro s hs
    exact Nat.primeFactors_prod (fun p hp =>
      Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp))
  apply card_le_card_of_injOn (fun s => ∏ p ∈ s, p)
  · intro s hs
    have hd := prod_dvd_prod_of_subset s n.primeFactors id (mem_powerset.mp hs)
    exact Nat.mem_divisors.mpr ⟨hd.trans (Nat.prod_primeFactors_dvd n),hn⟩
  · intro s hs t ht h
    exact (eq s hs).symm.trans ((congrArg Nat.primeFactors h).trans (eq t ht))

theorem phi_mul_tau (n : ℕ) : (n:ℝ) ≤ (n.totient:ℝ) * tau n := by
  by_cases hn : n = 0
  · simp [hn]
  have hp : 0 < ∏ p ∈ n.primeFactors, (p-1) := by
    apply prod_pos
    intro p h
    exact Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors h).one_lt
  have h₁ : (∏ p ∈ n.primeFactors, p) ≤ ∏ p ∈ n.primeFactors, 2*(p-1) := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p h
    have := (Nat.prime_of_mem_primeFactors h).two_le
    omega
  rw [prod_mul_distrib, prod_const] at h₁
  have H : n ≤ n.totient*n.divisors.card := by
    apply Nat.le_of_mul_le_mul_right _ hp
    rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
    exact Nat.mul_le_mul_left _ (h₁.trans (Nat.mul_le_mul_right _
      (primes_subsets_le_divisors hn)))
  unfold tau
  exact_mod_cast H

def harmonicMoment (k X : ℕ) : ℝ := ∑ n ∈ Icc 1 X, tau n^k / n

theorem harmonicMoment_nn (k X : ℕ) : 0 ≤ harmonicMoment k X :=
  sum_nonneg (fun n _ => div_nonneg (pow_nonneg (tau_nn n) k) (Nat.cast_nonneg n))

theorem antidiagonal_bound {X : ℕ} (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ n ∈ Icc 1 X, ∑ p ∈ n.divisorsAntidiagonal, f p) ≤
      ∑ p ∈ (Icc 1 X) ×ˢ (Icc 1 X), f p := by
  have hdis : Set.PairwiseDisjoint (↑(Icc 1 X) : Set ℕ) Nat.divisorsAntidiagonal := by
    intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro p ha hb
    exact hab ((Nat.mem_divisorsAntidiagonal.mp ha).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hb).1)
  rw [← Finset.sum_biUnion hdis]
  apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hf p)
  intro p hp
  obtain ⟨n,hn,hpn⟩ := mem_biUnion.mp hp
  have hm := (mem_Icc.mp hn).2
  have h₁ := Nat.fst_mem_divisors_of_mem_antidiagonal hpn
  have h₂ := Nat.snd_mem_divisors_of_mem_antidiagonal hpn
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₁,(Nat.divisor_le h₁).trans hm⟩,
    mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h₂,(Nat.divisor_le h₂).trans hm⟩⟩

theorem harmonicMoment_step (k X : ℕ) :
    harmonicMoment (k+1) X ≤ harmonicMoment k X ^ 2 := by
  let g := fun n : ℕ => tau n^k / (n:ℝ)
  have hg : ∀ n, 0 ≤ g n := fun n => div_nonneg (pow_nonneg (tau_nn n) k) (Nat.cast_nonneg _)
  have h := antidiagonal_bound (X := X) (fun p => g p.1 * g p.2)
    (fun p => mul_nonneg (hg _) (hg _))
  rw [sum_product, ← sum_mul_sum] at h
  rw [sq]
  refine le_trans ?_ h
  apply sum_le_sum
  intro n hn
  have he : tau n^(k+1)/(n:ℝ) = ∑ _p ∈ n.divisorsAntidiagonal, g n := by
    rw [sum_const, ← Nat.map_div_right_divisors, card_map, nsmul_eq_mul]
    dsimp only [g,tau]
    ring
  rw [he]
  apply sum_le_sum
  intro p hp
  have heq := (Nat.mem_divisorsAntidiagonal.mp hp).1
  dsimp only [g]
  rw [← heq, Nat.cast_mul, div_mul_div_comm, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (tau_nn _) (tau_mul _ _) k) (by positivity)

theorem harmonicMoment_le (k X : ℕ) :
    harmonicMoment k X ≤ logOne X ^ (2^k) := by
  induction k with
  | zero =>
    simpa only [harmonicMoment, logOne, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
      Rat.cast_natCast, pow_zero, pow_one, one_div] using harmonic_le_one_add_log X
  | succ k ih =>
    rw [pow_succ, pow_mul]
    exact (harmonicMoment_step k X).trans (pow_le_pow_left₀ (harmonicMoment_nn _ _) ih 2)

theorem divisor_moment_le (k X : ℕ) :
    ∑ n ∈ Icc 1 X, tau n^k ≤ X * logOne X ^ (2^k) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonicMoment_le k X) (Nat.cast_nonneg X))
  rw [harmonicMoment,mul_sum]
  apply sum_le_sum
  intro n hn
  have hp : (0:ℝ) < n := by exact_mod_cast (mem_Icc.mp hn).1
  have hle : (n:ℝ) ≤ X := by exact_mod_cast (mem_Icc.mp hn).2
  conv_lhs => rw [← mul_div_cancel₀ (tau n ^ k) hp.ne']
  exact mul_le_mul_of_nonneg_right hle (div_nonneg (pow_nonneg (tau_nn n) k) hp.le)

#print axioms phi_mul_tau
#print axioms harmonicMoment_le
#print axioms divisor_moment_le
end EHReflect
