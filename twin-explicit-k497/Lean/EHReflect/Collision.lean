import EHReflect.Packs

/-! A first moment of the number of touched primes suffices for
all cross-block collisions. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

theorem reciprocal_le {X : ℕ} {S : Finset ℕ} (hs : S ⊆ Icc 1 X) :
    ∑ p ∈ S, 1/(p:ℝ) ≤ logOne X := by
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans ?_
  simpa only [harmonicMoment,pow_zero,pow_one] using harmonicMoment_le 0 X

theorem prime_recip (X : ℕ) : ∑ p ∈ primes X, 1/(p:ℝ) ≤ logOne X :=
  reciprocal_le fun _ hp => mem_Icc.mpr ⟨(large_mem.mp hp).1.pos,(large_mem.mp hp).2.1⟩

namespace Pack

variable {α β : Type*} {X j : ℕ} {B C : ℝ} {P : Pack α} {Q : Pack β}

theorem Bound.avoid (h : P.Bound X B) {S : Finset ℕ} (hs : S ⊆ primes X) :
    (∑ i ∈ P.idx, if Disjoint S (P.supp i) then 0 else P.wt i) ≤
      S.card * (B*(1/pre X)) := by
  have ha (i) (hi : i ∈ P.idx) (p : ℕ) :
      0 ≤ if p ∈ P.supp i then P.wt i else 0 := by
    split; exacts [h.nn _ hi,le_rfl]
  rw [← nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ i ∈ P.idx, ∑ p ∈ S, if p ∈ P.supp i then P.wt i else 0 := by
      apply sum_le_sum
      intro i hi
      split
      · exact sum_nonneg fun p _ => ha i hi p
      · rename_i he
        obtain ⟨p,hp,hq⟩ := not_disjoint_iff.mp he
        simpa only [if_pos hq] using single_le_sum (f:=fun p =>
          if p ∈ P.supp i then P.wt i else 0) (fun p _ => ha i hi p) hp
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      exact (h.touch p (hs hp)).trans (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (by exact_mod_cast pre_pos X)
          (by exact_mod_cast (large_mem.mp (hs hp)).2.2.le)) h.nonneg)

theorem Bound.first (h : P.Bound X B) (v : P.Valid X j) :
    ∑ i ∈ P.idx, P.wt i * (P.supp i).card ≤ B * logOne X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_recip X) h.nonneg)
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum h.touch)
  rw [sum_comm]
  apply sum_le_sum
  intro i hi
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (v.supports i hi),
      sum_const,nsmul_eq_mul,mul_comm]

theorem Bound.collision (h : P.Bound X B) (v : P.Valid X j) (g : Q.Bound X C) :
    (∑ z ∈ P.idx ×ˢ Q.idx, if Disjoint (P.supp z.1) (Q.supp z.2) then 0
       else P.wt z.1 * Q.wt z.2) ≤ B * logOne X * (C*(1/pre X)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.first v)
    (mul_nonneg g.nonneg (by positivity)))
  rw [sum_product,sum_mul]
  apply sum_le_sum
  intro i hi
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.avoid (v.supports i hi)) (h.nn _ hi))
  rw [mul_sum]
  apply sum_le_sum
  intro l _
  split <;> simp

#print axioms Bound.collision
end Pack
end EHReflect.Arithmetic
