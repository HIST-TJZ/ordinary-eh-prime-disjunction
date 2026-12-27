import EHReflect.WholeRoute
import EHReflect.TripleMoment

/-! Uniform divisor bounds on arbitrary central integers, including
those with repeated prime factors. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack Opened

variable {X n m k : ℕ} {o : Mode} {J : Test} {K : Finset ℕ} {M δ : ℝ}

def matchesAt (o : Mode) (X m k : ℕ) (K : Finset ℕ) (s : Bool) (n : ℕ) :=
  ((expansion X k K).live X m).filter fun z =>
    Short.val (firstSet s z) ∣ o.Y X n ∧ Short.val (lastSet s z) ∣ o.Z X n

theorem matches_card (o : Mode) (hX : 36 ≤ X) (hn : n ∈ ambient X)
    (hk : K ⊆ insert 1 (primes X)) (m k : ℕ) (s : Bool) :
    ((matchesAt o X m k K s n).card:ℝ) ≤ peak X n ^ (2*(k+5)) := by
  let I := matchesAt o X m k K s n
  let Q := o.Y X n * o.Z X n
  have hp : 0 < Q := Nat.mul_pos (mem_Icc.mp (columns_range o hX hn).1).1
    (mem_Icc.mp (columns_range o hX hn).2).1
  have hi : I ⊆ (expansion X k K).idx :=
    fun _ he => (live_mem.mp (mem_filter.mp he).1).1
  have v := expansion_valid hk k
  have hh : Fibre I (fun _ => Q) (k+5) := by
    apply Fibre.of_code (v.encode.mono hi) (fun i he => v.length i (hi he))
    intro z hz d hd
    have he := (assigned X k m K s).apart z (mem_filter.mp hz).1
    refine (v.divides _ (hi hz) d hd).trans ?_
    rw [← joint X k K s z,val_union he]
    exact Nat.mul_dvd_mul (mem_filter.mp hz).2.1 (mem_filter.mp hz).2.2
  have h₁ : (I.card:ℝ) ≤ tau Q ^ (k+5) := by simpa using hh Q hp
  have ha := peak_both o X n
  rw [pow_mul]
  exact h₁.trans (pow_le_pow_left₀ (tau_nn _) ((tau_mul _ _).trans
    ((mul_le_mul ha.1 ha.2 (tau_nn _) (peak_pos _ _)).trans_eq (sq _).symm)) _)

theorem Test.ShortTest.index_bound (t : J.ShortTest o X k K δ M)
    (hX : 36 ≤ X) (hn : n ∈ ambient X) (m : ℕ) :
    |J.indexSum o X m k K n| ≤ M * peak X n ^ (2*(k+5)) := by
  simp only [Test.indexSum,Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (matches_card o hX hn t.set m k J.side) t.nn)
  rw [mul_comm M,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ he => t.bound _ (live_mem.mp (mem_filter.mp he).1).1

#print axioms Test.ShortTest.index_bound
end EHReflect.Arithmetic
