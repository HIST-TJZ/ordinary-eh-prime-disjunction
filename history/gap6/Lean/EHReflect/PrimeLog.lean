import EHReflect.ShortKernel
import Mathlib.Data.Nat.Factorization.Basic

/-! Elementary logarithm bounds for prime sets. No prime number theorem
or asymptotic Mertens estimate is needed here. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {P : Finset ℕ} {n p Y : ℕ}

theorem sum_log_val (hp : Primes P) :
    ∑ p ∈ P, Real.log p = Real.log (val P) := by
  rw [val,Nat.cast_prod,Real.log_prod]
  intro p h
  exact_mod_cast (hp p h).ne_zero

theorem sum_log_dvd (hn : 0 < n) (hp : Primes P) :
    ∑ p ∈ P.filter (fun p => p ∣ n), Real.log p ≤ Real.log n := by
  let S := P.filter fun p => p ∣ n
  have hS : S ⊆ n.primeFactors := fun p h =>
    Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2,hn.ne'⟩
  have hh : Primes S := fun p h => hp p (mem_filter.mp h).1
  have hd : val S ∣ n := (prod_dvd_prod_of_subset S n.primeFactors id hS).trans
    (Nat.prod_primeFactors_dvd n)
  rw [sum_log_val hh]
  exact Real.log_le_log (by exact_mod_cast val_pos hh) (by exact_mod_cast Nat.le_of_dvd hn hd)

theorem log_count (Y : ℕ) (hp : Primes P) :
    ∑ p ∈ P, Real.log p * (↑(Y/p) : ℝ) ≤ Y*Real.log Y := by
  have he : ∀ p : ℕ, Real.log p * (↑(Y/p) : ℝ) =
      ∑ i ∈ range Y, if p ∣ i+1 then Real.log p else 0 := by
    intro p
    rw [← Finset.sum_filter,sum_const,Nat.card_multiples,nsmul_eq_mul,mul_comm]
  simp_rw [he]
  rw [sum_comm]
  have hh : Y*Real.log Y = ∑ _ ∈ range Y, Real.log Y := by simp
  rw [hh]
  apply sum_le_sum
  intro i hi
  rw [← Finset.sum_filter]
  exact (sum_log_dvd (Nat.succ_pos i) hp).trans (Real.log_le_log
    (by positivity) (by exact_mod_cast (show i+1 ≤ Y from mem_range.mp hi)))

theorem double_floor (hp : 0 < p) (h : p ≤ Y) :
    (Y:ℝ)/p ≤ 2*(↑(Y/p) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hp : 0 < (p:ℝ))]
  have he := Nat.div_add_mod Y p
  have ht := Nat.mod_lt Y hp
  have hl := Nat.div_pos h hp
  have hb : p ≤ p*(Y/p) := Nat.le_mul_of_pos_right _ hl
  exact_mod_cast (show Y ≤ 2*(Y/p)*p by rw [mul_assoc,mul_comm (Y/p)]; omega)

theorem prime_log_le (hp : Primes P) (hY : ∀ p ∈ P, p ≤ Y) :
    ∑ p ∈ P, Real.log p / p ≤ 2*Real.log Y := by
  by_cases hy : Y = 0
  · have h : P = ∅ := eq_empty_of_forall_not_mem fun p h => by
      have := hY p h
      have := (hp p h).pos
      omega
    simp [h,hy]
  have hh : 0 < (Y:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hh
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (log_count Y hp) (show (0:ℝ) ≤ 2 by norm_num)).trans
    (le_of_eq (by ring)))
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p h
  have hi := mul_le_mul_of_nonneg_left (double_floor (hp p h).pos (hY p h))
    (Real.log_natCast_nonneg p)
  convert hi using 1 <;> ring

theorem prime_cost (hp : Primes P) (hY : ∀ p ∈ P, p ≤ Y) :
    ∑ p ∈ P, Real.log p / ((p:ℝ)-1) ≤ 4*Real.log Y := by
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (prime_log_le hp hY)
    (show (0:ℝ) ≤ 2 by norm_num)).trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro p h
  have hh : (2:ℝ) ≤ p := by exact_mod_cast (hp p h).two_le
  have ht := Real.log_natCast_nonneg p
  rw [← mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

#print axioms prime_log_le
#print axioms prime_cost
end EHReflect.Short
