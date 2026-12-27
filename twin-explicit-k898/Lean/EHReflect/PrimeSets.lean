import EHReflect.MassLimit
import EHReflect.Single

/-! The exact finite normalization D and loss incurred by removing
large prime divisors of a marked integer. -/
noncomputable section
namespace EHReflect.Short
open Finset

def below (w : ℕ) := (Icc 1 w).filter Nat.Prime
def large (X w : ℕ) := (below X).filter fun p => w < p
def D (X w : ℕ) := mass X (large X w)

structure Window (X w : ℕ) : Prop where
  lower : 1 ≤ Real.log w
  le : w ≤ X
  gap : Real.log X ≤ w

variable {X w n p : ℕ} {U : Finset ℕ}

theorem below_mem : p ∈ below w ↔ p.Prime ∧ p ≤ w := by
  rw [below,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩

theorem large_mem : p ∈ large X w ↔ p.Prime ∧ p ≤ X ∧ w < p := by
  rw [large,mem_filter,below_mem,and_assoc]

theorem prime_below (w : ℕ) : Primes (below w) := fun _ h => (below_mem.mp h).1
theorem prime_large (X w : ℕ) : Primes (large X w) := fun _ h => (large_mem.mp h).1
theorem cost_below (w : ℕ) : cost (below w) ≤ 4*Real.log w :=
  prime_cost (prime_below w) fun _ h => (below_mem.mp h).2

theorem avoid_large (hn : n ∈ avoid X (large X w)) : n.primeFactors ⊆ below w := by
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := avoid_mem.mp hn
  exact below_mem.mpr ⟨hp,le_of_not_gt fun e =>
    h₃ p (large_mem.mpr ⟨hp,(Nat.le_of_dvd h₁ hd).trans h₂,e⟩) hd⟩

theorem avoid_sdiff (hn : n ∈ avoid X (large X w \ U)) :
    n.primeFactors ⊆ below w ∪ U := by
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := avoid_mem.mp hn
  by_cases hu : p ∈ U
  · exact mem_union_right _ hu
  exact mem_union_left _ (below_mem.mpr ⟨hp,le_of_not_gt fun e =>
    h₃ p (mem_sdiff.mpr ⟨large_mem.mpr ⟨hp,(Nat.le_of_dvd h₁ hd).trans h₂,e⟩,hu⟩) hd⟩)

theorem D_lower (hw : w ≤ X) : Real.log w ≤ D X w := by
  have h₁ : Icc 1 w ⊆ avoid X (large X w) := by
    intro n hn
    obtain ⟨ha,hb⟩ := mem_Icc.mp hn
    exact avoid_mem.mpr ⟨⟨ha,hb.trans hw⟩,fun p hp hd =>
      (not_le_of_gt (large_mem.mp hp).2.2) ((Nat.le_of_dvd ha hd).trans hb)⟩
  have hh : Real.log w ≤ ∑ n ∈ Icc 1 w, 1/(n:ℝ) := by
    simpa only [Nat.floor_natCast,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,
      one_div] using log_le_harmonic_floor (w:ℝ) (Nat.cast_nonneg w)
  exact hh.trans (sum_le_sum_of_subset_of_nonneg h₁ (fun _ _ _ => by positivity))

theorem Window.pos (h : Window X w) : 0 < (w:ℝ) :=
  zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg w)).mp (zero_lt_one.trans_le h.lower))

theorem Window.log_pos (h : Window X w) : 0 < Real.log X :=
  (zero_lt_one.trans_le h.lower).trans_le (Real.log_le_log h.pos (by exact_mod_cast h.le))

theorem Window.D_pos (h : Window X w) : 0 < D X w :=
  (zero_lt_one.trans_le h.lower).trans_le (D_lower h.le)

theorem Window.D_le (h : Window X w) : D X w ≤ 18 * Real.log w :=
  (mass_bound (prime_below w) (fun _ e => avoid_large e) (by linarith [h.lower])
    (cost_below w)).trans (by linarith [h.lower])

theorem Window.cost_extra (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) : cost U ≤ 1 := by
  have hp : Primes U := fun _ e => prime_large X w _ (hu e)
  apply le_trans _ ((div_le_one h.pos).mpr (hl.trans h.gap))
  rw [← sum_log_val hp,Finset.sum_div]
  apply sum_le_sum
  intro p he
  have hp' : (w:ℝ)+1 ≤ p := by exact_mod_cast (large_mem.mp (hu he)).2.2
  exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg p) h.pos (by linarith)

theorem Window.mass_extra (h : Window X w) (hu : U ⊆ large X w)
    (hl : Real.log (val U) ≤ Real.log X) : mass X (large X w \ U) ≤ 22*Real.log w := by
  have hp : Primes (below w ∪ U) := fun p e =>
    (mem_union.mp e).elim (prime_below w p) (fun he => prime_large X w _ (hu he))
  have hd : Disjoint (below w) U := disjoint_left.mpr fun _ ha hb =>
    (not_le_of_gt (large_mem.mp (hu hb)).2.2) (below_mem.mp ha).2
  have he : cost (below w ∪ U) ≤ 5*Real.log w := by
    rw [cost,sum_union hd]
    exact (add_le_add (cost_below w) (h.cost_extra hu hl)).trans (by linarith [h.lower])
  refine (mass_bound hp (fun _ e => avoid_sdiff e) (by linarith [h.lower]) he).trans ?_
  linarith [h.lower]

#print axioms Window.mass_extra
#print axioms D_lower
end EHReflect.Short
