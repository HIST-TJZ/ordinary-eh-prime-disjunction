import EHReflect.FloorWidth

/-! Geometric estimates with no dependence on the number of bands. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Four

def fringe (J N : ℕ) :=
  (range N ×ˢ range N).filter (fun z => J ≤ z.1 ∨ J ≤ z.2)

theorem dy_finite (N : ℕ) : ∑ i ∈ range N, dy i = 2-2*dy N := by
  induction N with
  | zero => norm_num [dy]
  | succ N ih => rw [sum_range_succ,ih,dy_succ,low]; ring

theorem dy_total (N : ℕ) : ∑ i ∈ range N, dy i ≤ 2 :=
  (dy_finite N).le.trans (sub_le_self _ (mul_nonneg (by norm_num) (dy_pos _).le))

theorem dy_tail (J N : ℕ) :
    ∑ i ∈ range N, (if J ≤ i then dy i else 0) ≤ 2 * dy J := by
  by_cases h : J ≤ N
  · have he : ∑ i ∈ range N, (if i < J then dy i else 0) = 2-2*dy J := by
      have hh : (range N).filter (fun i => i < J) = range J := by
        ext i
        simp only [mem_filter,mem_range]
        omega
      rw [← sum_filter,hh,dy_finite]
    have ht : ∑ i ∈ range N, (if J ≤ i then dy i else 0) +
        ∑ i ∈ range N, (if i < J then dy i else 0) = ∑ i ∈ range N, dy i := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      by_cases hh : J ≤ i
      · simp [hh,not_lt.mpr hh]
      · simp [hh,lt_of_not_ge hh]
    linarith only [he,ht,dy_total N]
  · rw [sum_eq_zero (fun i hi => if_neg (show ¬ J ≤ i by
      have := mem_range.mp hi; omega))]
    exact mul_nonneg (by norm_num) (dy_pos _).le

theorem fringe_le (J N : ℕ) : ∑ z ∈ fringe J N, dy z.1 * dy z.2 ≤ 8 * dy J := by
  have hl (i : ℕ) : 0 ≤ if J ≤ i then dy i else 0 := by
    split
    · exact (dy_pos _).le
    · exact le_rfl
  have ha := mul_le_mul (dy_tail J N) (dy_total N) (sum_nonneg fun _ _ => (dy_pos _).le)
    (mul_nonneg (by norm_num) (dy_pos _).le)
  have hb := mul_le_mul (dy_total N) (dy_tail J N) (sum_nonneg fun _ _ => hl _) (by norm_num)
  refine le_trans ?_ ((add_le_add ha hb).trans_eq (by ring))
  rw [fringe,sum_filter,sum_product,sum_mul_sum,sum_mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have hi := dy_pos i
  have hj := dy_pos j
  by_cases h : J ≤ i <;> by_cases h' : J ≤ j <;>
    simp [h,h',mul_nonneg hi.le hj.le]

#print axioms fringe_le
end EHReflect.Arithmetic
