import EHReflect.GridConclusion

/-! Restrict the unrolled harmonic mass to its logarithmic support, including both integer endpoints. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X : ℕ} {a b D : ℝ} {G : ℝ → ℝ}

theorem sector (hl : 0 < Real.log X) (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : 0 ≤ D) (hle : ∀ x, 0 ≤ x → |G x| ≤ D)
    (hg : ∀ x, x ≤ a ∨ b < x → G x = 0) :
    -harm (Real.log X) X ∅ (fun t => -|G t|) 0 ≤ D * ((b-a)*Real.log X+2) := by
  let L := Finset.Icc 1 (threshold X a)
  let U := Finset.Icc 1 (threshold X b)
  let C := Finset.Icc 1 X
  have hs : L ⊆ U := by
    intro n hn
    obtain ⟨hn,h⟩ := mem_Icc.mp hn
    exact mem_Icc.mpr ⟨hn,(threshold_mem hn hl).mpr (((threshold_mem hn hl).mp h).trans hab)⟩
  have hw : (∑ n ∈ U \ L, 1/(n:ℝ)) ≤ (b-a)*Real.log X + 2 := by
    rw [sum_sdiff_eq_sub hs]
    unfold U L
    rw [← harmNum_sum,← harmNum_sum]
    have h := (harmNum_bounds (threshold X b)).2
    unfold logOne at h
    linarith only [h,(harmNum_bounds (threshold X a)).1,(threshold_log X ha).2,
      (threshold_log X (ha.trans hab)).1,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [harm,avoid_empty,← sum_neg_distrib]
  simp only [zero_add,neg_div,neg_neg]
  let f := fun n : ℕ => |G (part (Real.log X) n)| / n
  have ht : ∑ n ∈ C ∩ (U \ L), f n = ∑ n ∈ C, f n := by
    apply sum_subset inter_subset_left
    intro n hn he
    have hp := (mem_Icc.mp hn).1
    have h : part (Real.log X) n ≤ a ∨ b < part (Real.log X) n := by
      by_contra! h
      exact he (Finset.mem_inter.mpr ⟨hn,mem_sdiff.mpr ⟨mem_Icc.mpr
        ⟨hp,(threshold_mem hp hl).mpr h.2⟩,fun hh => not_le.mpr h.1
        ((threshold_mem hp hl).mp (mem_Icc.mp hh).2)⟩⟩)
    simp [f,hg _ h]
  change ∑ n ∈ C, f n ≤ _
  rw [← ht]
  refine (sum_le_sum_of_subset_of_nonneg inter_subset_right
    (fun n _ _ => (show 0 ≤ f n by unfold f; positivity))).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left hw hd)
  rw [mul_sum]
  apply sum_le_sum
  intro n _
  rw [mul_one_div]
  exact div_le_div_of_nonneg_right (hle _ (part_nn hl n)) (Nat.cast_nonneg n)

#print axioms sector

end EHReflect.Resolution.Localize
