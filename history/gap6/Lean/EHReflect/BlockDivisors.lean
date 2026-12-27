import EHReflect.Hits

/-! Products of indicators, and the exact denominators of their main terms. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {U V : Finset ℕ} {n : ℕ}

theorem primes_mono (h : Primes V) (hs : U ⊆ V) : Primes U := fun _ hp => h _ (hs hp)
theorem primes_union (hu : Primes U) (hv : Primes V) : Primes (U ∪ V) :=
  fun p he => (mem_union.mp he).elim (hu p) (hv p)

theorem val_totient (h : Primes U) : ((val U).totient:ℝ) = tot U := by
  rw [Nat.totient_eq_div_primeFactors_mul,val_factors h,
    show val U / (∏ p ∈ U,p) = 1 from Nat.div_self (val_pos h),one_mul,Nat.cast_prod,tot]
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (h p hp).pos,Nat.cast_one]

theorem tot_pos (hp : Primes U) : 0 < tot U := by
  rw [← val_totient hp]
  exact_mod_cast Nat.totient_pos.mpr (val_pos hp)

theorem tot_ge (h : Primes U) : 1 ≤ tot U := by
  rw [← val_totient h]
  exact_mod_cast (show 1 ≤ (val U).totient from Nat.totient_pos.mpr (val_pos h))

theorem tot_union (h : Disjoint U V) : tot (U ∪ V) = tot U * tot V := prod_union h

theorem val_divides (h : Primes U) : val U ∣ n ↔ ∀ p ∈ U, p ∣ n := by
  constructor
  · exact fun hn p hp => (dvd_prod_of_mem id hp).trans hn
  · intro hd
    by_cases hn : n = 0
    · simp [hn]
    have hs : U ⊆ n.primeFactors :=
      fun p hp => Nat.mem_primeFactors.mpr ⟨h p hp,hd p hp,hn⟩
    exact (prod_dvd_prod_of_subset U n.primeFactors id hs).trans (Nat.prod_primeFactors_dvd n)

theorem dvd_union (hu : Primes U) (hv : Primes V) :
    val (U ∪ V) ∣ n ↔ val U ∣ n ∧ val V ∣ n := by
  rw [val_divides (primes_union hu hv),val_divides hu,val_divides hv,forall_mem_union]

end EHReflect.Short
namespace EHReflect.Arithmetic
open Finset Short

variable {U V : Finset ℕ} {n : ℕ}

theorem prod_divides (h : Primes U) (n : ℕ) :
    ∏ p ∈ U, divides p n = divides (Short.val U) n := by
  conv_rhs => rw [divides]
  by_cases hd : Short.val U ∣ n
  · rw [if_pos hd]
    exact prod_eq_one fun p hp => if_pos ((val_divides h).mp hd p hp)
  · rw [if_neg hd]
    have hh := mt (val_divides h).mpr hd
    push_neg at hh
    obtain ⟨p,hp,hp'⟩ := hh
    exact prod_eq_zero hp (if_neg hp')

theorem divides_union (hu : Primes U) (hv : Primes V) (n : ℕ) :
    divides (Short.val (U ∪ V)) n = divides (Short.val U) n * divides (Short.val V) n := by
  simp only [divides,dvd_union hu hv]
  split_ifs <;> simp_all

namespace Mode

def event (o : Mode) (X n : ℕ) (U V : Finset ℕ) :=
  divides (Short.val U) (o.Y X n) * divides (Short.val V) (o.Z X n)

theorem event_eq (o : Mode) (X n : ℕ) (U V : Finset ℕ) :
    o.event X n U V = if Short.val U ∣ o.Y X n ∧ Short.val V ∣ o.Z X n then 1 else 0 := by
  simp only [event,divides]
  split_ifs <;> simp_all

theorem event_nn (o : Mode) (X n : ℕ) (U V : Finset ℕ) : 0 ≤ o.event X n U V := by
  rw [event_eq]
  split <;> norm_num

theorem event_mul (o : Mode) (X n : ℕ) {A B : Finset ℕ}
    (hu : Primes U) (hv : Primes V) (ha : Primes A) (hb : Primes B) :
    o.event X n U V * o.event X n A B = o.event X n (U ∪ A) (V ∪ B) := by
  rw [event,event,event,divides_union hu ha,divides_union hv hb]
  ring

#print axioms event_mul
#print axioms val_totient
end Mode
end EHReflect.Arithmetic
