import EHReflect.PulseMass
import EHReflect.DyadicScales

/-! The reciprocal mass of the eligible primes grows at most linearly in the number of binary intervals. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Four

variable {X : ℕ} {P : Finset ℕ} {b : ℝ}

def eligibleSet (X : ℕ) (b : ℝ) := (primes X).filter (fun p => b ≤ coord X p)

theorem eligible_sub (X : ℕ) (b : ℝ) : eligibleSet X b ⊆ primes X :=
  filter_subset _ _

theorem one_band (hl : 0 < Real.log X) (hb : 0 < b) (hP : P ⊆ upto X b)
    (hlo : ∀ p ∈ P, b/2 ≤ coord X p) :
    ∑ p ∈ P, 1/(p:ℝ) ≤ 4 := by
  have ht : ∑ p ∈ P, primeWt X p ≤ 2*b := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg hP ?_) (cum_le hl hb.le)
    intro p hp _
    exact mul_nonneg (by positivity) (coord_range hl (upto_mem.mp hp).1).1.le
  apply le_of_mul_le_mul_right _ (half_pos hb)
  rw [sum_mul]
  exact (sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hlo _ hp)
    (by positivity : (0:ℝ) ≤ 1/(p:ℝ))).trans (ht.trans_eq (by ring))

theorem many_bands (hl : 0 < Real.log X) (hP : P ⊆ primes X) (n : ℕ)
    (hlo : ∀ p ∈ P, dy n ≤ coord X p) :
    ∑ p ∈ P, 1/(p:ℝ) ≤ 4*((n:ℝ)+1) := by
  induction n generalizing P with
  | zero =>
    have h : P ⊆ upto X 1 := fun _ hp => upto_mem.mpr ⟨hP hp,(coord_range hl (hP hp)).2⟩
    have e := one_band hl one_pos h (fun p hp => le_trans (by norm_num [dy]) (hlo p hp))
    simpa using e
  | succ n ih =>
    let f := fun p => coord X p ≤ dy n
    have hn : P.filter f ⊆ upto X (dy n) := fun _ hp =>
      upto_mem.mpr ⟨hP (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
    have h₁ := one_band hl (dy_pos n) hn (fun p hp => by
      simpa only [dy_succ,low] using hlo p (mem_filter.mp hp).1)
    have h₂ := ih (P:=P.filter (fun p => ¬ f p))
      (fun _ h => hP (mem_filter.mp h).1)
      (fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le)
    rw [← sum_filter_add_sum_filter_not P f]
    push_cast
    exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem eligible_mass (hl : 0 < Real.log X) {n : ℕ} (hn : n ≤ 8191)
    (hb : dy n ≤ b) : ∑ p ∈ eligibleSet X b, 1/(p:ℝ) ≤ 32768 := by
  have hv := many_bands hl (eligible_sub X b) n fun _ h => hb.trans (mem_filter.mp h).2
  exact hv.trans (by linarith only [show (n:ℝ) ≤ 8191 by exact_mod_cast hn])

#print axioms eligible_sub
#print axioms one_band
#print axioms many_bands
#print axioms eligible_mass

end EHReflect.Resolution.Thin
