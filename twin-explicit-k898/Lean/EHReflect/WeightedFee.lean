import EHReflect.Fibre
import EHReflect.CleanError

/-! Grouping the resulting endpoints by modulus. The two extra powers
of the divisor count account for the small subset and its root choices. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

variable {α : Type*} {I : Finset α} {q : α → ℕ} {j k X m : ℕ}

theorem Fibre.bound (h : Fibre I q j) {N : Finset ℕ} (hn : ∀ n ∈ N, 0 < n)
    (hq : ∀ i ∈ I, q i ∈ N) {w : α → ℝ} (hw : ∀ i ∈ I, w i ≤ tau (q i)^k)
    {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ i ∈ I, w i * f (q i) ≤ ∑ n ∈ N, tau n ^ (j+k) * f n := by
  rw [← sum_fiberwise_of_maps_to hq]
  apply sum_le_sum
  intro n hN
  rw [pow_add]
  have he : ∑ i ∈ I.filter (fun i => q i = n), w i * f (q i) =
      (∑ i ∈ I.filter (fun i => q i = n), w i) * f n := by
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [(mem_filter.mp hi).2]
  rw [he]
  apply mul_le_mul_of_nonneg_right _ (hf n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h n (hn n hN)) (pow_nonneg (tau_nn _) _))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  obtain ⟨ha,hb⟩ := mem_filter.mp hi
  exact (hw i ha).trans (by rw [hb])

theorem Fibre.main (h : Fibre I q j) (hq : ∀ i ∈ I, q i ∈ Icc 1 X) :
    ∑ i ∈ I, 1/((q i).totient:ℝ) ≤ logOne X ^ (2^(j+1)) := by
  have ht (i) (hi : i ∈ I) : 1/((q i).totient:ℝ) ≤ tau (q i) * (1/(q i:ℝ)) := by
    have hp : 0 < q i := (mem_Icc.mp (hq i hi)).1
    have hh : 0 < ((q i).totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hp
    rw [mul_one_div,div_le_div_iff₀ hh (by positivity),one_mul,mul_comm]
    exact phi_mul_tau _
  refine (sum_le_sum ht).trans ?_
  have hh := h.bound (fun _ hn => (mem_Icc.mp hn).1) hq
    (w:=fun i => tau (q i)) (k:=1) (fun _ _ => by rw [pow_one])
    (f:=fun n => 1/(n:ℝ)) (fun _ => by positivity)
  refine hh.trans ?_
  simp only [mul_one_div]
  exact harmonicMoment_le _ _

namespace Mode

def level (o : Mode) (X m k q : ℕ) :=
  ∀ S ∈ deck (Short.below (pre X)) (layers X),
    q*Short.val S ∈ moduli (o.leftEnd X m) k ∧ q*Short.val S ∈ moduli (o.rightEnd X m) k

def fees (o : Mode) (X m k j : ℕ) :=
  weightedError (o.rightEnd X m) k (j+2) + weightedError (o.leftEnd X m) k (j+2)

variable {o : Mode}

theorem fibre_fee (h : Fibre I q j) (hl : ∀ i ∈ I, o.level X m k (q i)) :
    ∑ i ∈ I, o.fee X m (q i) ≤ o.fees X m k j := by
  let J := deck (Short.below (pre X)) (layers X)
  let v := fun z : α × Finset ℕ => q z.1 * Short.val z.2
  let w := fun z : α × Finset ℕ => (2:ℝ)^z.2.card
  have hc : Fibre (I ×ˢ J) v (j+1) := h.extend (prime_below _) (filter_subset _ _)
  have hp (Y n : ℕ) (hn : n ∈ moduli Y k) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hy (z : α × Finset ℕ) (hz : z ∈ I ×ˢ J) :
      v z ∈ moduli (o.leftEnd X m) k ∧ v z ∈ moduli (o.rightEnd X m) k :=
    hl _ (mem_product.mp hz).1 _ (mem_product.mp hz).2
  have hv (z : α × Finset ℕ) (hz : z ∈ I ×ˢ J) : w z ≤ tau (v z)^1 := by
    rw [pow_one]
    exact subset_tau (primes_mono (prime_below _) (deck_mem.mp (mem_product.mp hz).2).1)
      (hp _ _ (hy z hz).1) (dvd_mul_left _ _)
  have hu := hc.bound (hp _) (fun z hz => (hy z hz).2) hv (maxErr_nonneg (o.rightEnd X m))
  have ht := hc.bound (hp _) (fun z hz => (hy z hz).1) hv (maxErr_nonneg (o.leftEnd X m))
  rw [show (∑ i ∈ I, o.fee X m (q i)) =
        ∑ z ∈ I ×ˢ J, w z * o.endsError X m (v z) by rw [sum_product]; rfl]
  simp only [endsError,mul_add,sum_add_distrib]
  exact add_le_add hu ht

#print axioms fibre_fee
#print axioms Fibre.main
end Mode
end EHReflect.Arithmetic
