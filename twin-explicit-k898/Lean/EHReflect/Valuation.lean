import EHReflect.PrimeLog
import EHReflect.KernelNorm

/-! Harmonic measure of a divisor-closed set of integers.
Large exceptional factors will be controlled by their logarithmic cost. -/
noncomputable section
namespace EHReflect.Short
open Finset

def Down (A : Finset ℕ) := ∀ n ∈ A, 0 < n ∧ ∀ d, d ∣ n → d ∈ A
def wt (A : Finset ℕ) := ∑ n ∈ A, 1/(n:ℝ)
def logWt (A : Finset ℕ) := ∑ n ∈ A, Real.log n/(n:ℝ)
def orderWt (A : Finset ℕ) (p : ℕ) := ∑ n ∈ A, (n.factorization p:ℝ) / n
def cost (S : Finset ℕ) := ∑ p ∈ S, Real.log p / ((p:ℝ)-1)

variable {A P : Finset ℕ} {n p : ℕ}

theorem wt_nn (A : Finset ℕ) : 0 ≤ wt A := sum_nonneg fun _ _ => by positivity

theorem avoid_down (X : ℕ) (P : Finset ℕ) : Down (avoid X P) := by
  intro n hn
  obtain ⟨⟨ha,hb⟩,hc⟩ := avoid_mem.mp hn
  exact ⟨ha,fun d hd => avoid_mem.mpr ⟨⟨Nat.pos_of_dvd_of_pos hd ha,
    (Nat.le_of_dvd ha hd).trans hb⟩,fun q hq h => hc q hq (h.trans hd)⟩⟩

theorem log_decompose (hn : 0 < n) (h : n.primeFactors ⊆ P) :
    Real.log n = ∑ p ∈ P, Real.log p * (n.factorization p:ℝ) := by
  have he : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n :=
    Nat.factorization_prod_pow_eq_self hn.ne'
  have hh : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ) ^ (n.factorization p) := by
    exact_mod_cast he.symm
  conv_lhs => rw [hh,Real.log_prod _ _ (fun p hp => pow_ne_zero _
    (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))]
  simp_rw [Real.log_pow]
  rw [← sum_subset (f:=fun p : ℕ => Real.log p * (n.factorization p:ℝ)) h]
  · apply sum_congr rfl
    intro p _
    ring
  · intro p _ hp
    have ht : n.factorization p = 0 := not_ne_iff.mp
      (fun e => hp (by rwa [← Nat.support_factorization,Finsupp.mem_support_iff]))
    rw [ht,Nat.cast_zero,mul_zero]

theorem order_step (h : Down A) (hp : p.Prime) :
    (p:ℝ) * orderWt A p ≤ wt A + orderWt A p := by
  let B := A.filter (fun m => p*m ∈ A)
  have he : orderWt A p = ∑ m ∈ B, ((p*m).factorization p:ℝ) / (p*m:ℕ) := by
    have hh : ∑ n ∈ A.filter (fun n => p ∣ n), (n.factorization p:ℝ)/n = orderWt A p := by
      apply sum_subset (filter_subset _ _)
      intro n hn hh
      have hd : ¬ p ∣ n := fun hd => hh (mem_filter.mpr ⟨hn,hd⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hd,Nat.cast_zero,zero_div]
    rw [← hh]
    symm
    refine sum_bij' (fun m _ => p*m) (fun n _ => n/p) ?_ ?_
      (fun _ _ => Nat.mul_div_cancel_left _ hp.pos)
      (fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2) (fun _ _ => rfl)
    · intro m hm
      exact mem_filter.mpr ⟨(mem_filter.mp hm).2,dvd_mul_right _ _⟩
    · intro n hn
      obtain ⟨ha,hb⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨(h n ha).2 _ (Nat.div_dvd_of_dvd hb),
        (Nat.mul_div_cancel' hb).symm ▸ ha⟩
  conv_lhs => rw [he]
  rw [wt,orderWt,mul_sum,← sum_add_distrib]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show B ⊆ A from filter_subset _ _)
    (f:=fun n : ℕ => 1/(n:ℝ) + (n.factorization p:ℝ)/n) (fun n _ _ => by positivity))
  apply sum_le_sum
  intro m hm
  have hn := (h _ (mem_filter.mp hm).1).1
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  rw [Nat.factorization_mul hp.ne_zero hn.ne',Finsupp.add_apply,hp.factorization_self,
    Nat.cast_add,Nat.cast_one,Nat.cast_mul]
  exact le_of_eq (by field_simp; ring)

theorem order_le (h : Down A) (hp : p.Prime) : orderWt A p ≤ wt A / ((p:ℝ)-1) := by
  have ha : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  rw [le_div_iff₀ (by linarith)]
  nlinarith [order_step h hp]

theorem logWt_le (h : Down A) (hp : Primes P) (hP : ∀ n ∈ A, n.primeFactors ⊆ P) :
    logWt A ≤ wt A * cost P := by
  have he : logWt A = ∑ n ∈ A, ∑ p ∈ P, Real.log p * ((n.factorization p:ℝ)/n) := by
    apply sum_congr rfl
    intro n hn
    rw [log_decompose (h n hn).1 (hP n hn),Finset.sum_div]
    simp only [mul_div_assoc]
  rw [he,sum_comm,cost,mul_sum]
  apply sum_le_sum
  intro p hh
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (order_le h (hp p hh)) (Real.log_natCast_nonneg p)).trans
    (le_of_eq (by ring))

#print axioms logWt_le
end EHReflect.Short
