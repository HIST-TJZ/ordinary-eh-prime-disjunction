import EHReflect.FractionCoefficients

/-! Summing the coefficient difference over a rectangle. The omitted origin supplies the constant one. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem corrected (i j : ℕ) :
    left i j - right i j = u i*(v j-pre j) - (if i=0 then if j=0 then 1 else 0 else 0) := by
  rcases eq_zero_or_pos (i+j) with he|he
  · rw [show i=0 by omega,show j=0 by omega]
    simp [u,v,seq,left,right,pre]
  rw [diagonal he]
  split_ifs <;> first | omega | ring

theorem vtel (j : ℕ) : (∑ k ∈ range (j+1), (v k-pre k)) = v j := by
  rw [sum_sub_distrib,sum_range_succ,(sum_range_succ' pre j)]
  simp only [pre,add_zero,add_sub_cancel_left]

theorem vrow (j : ℕ) :
    (∑ r ∈ range (j+1), (if r=0 then (1:ℝ) else 0)) = 1 := by simp

theorem rectangle (i j : ℕ) :
    1+(∑ k ∈ range i, b k j)-(∑ l ∈ range j, b i l) =
      (∑ k ∈ range (i+1), u k)*v j := by
  have hx := sum_congr (rfl : range (i+1)=range (i+1)) fun k _ =>
    sum_congr (rfl : range (j+1)=range (j+1)) fun l _ => corrected k l
  simp only [sum_sub_distrib,← mul_sum,vtel,← sum_mul] at hx
  have h₁ : (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), left k l) =
      (∑ k ∈ range i, ∑ l ∈ range j, b k l) + ∑ k ∈ range i, b k j := by
    rw [sum_range_succ']
    simp only [left,sum_const_zero,add_zero,sum_range_succ (n:=j),sum_add_distrib]
  have h₂ : (∑ k ∈ range (i+1), ∑ l ∈ range (j+1), right k l) =
      (∑ k ∈ range i, ∑ l ∈ range j, b k l) + ∑ l ∈ range j, b i l := by
    simp only [sum_range_succ' (n:=j),right,add_zero]
    rw [sum_range_succ]
  have h₃ : (∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
      (if k=0 then if l=0 then (1:ℝ) else 0 else 0)) = 1 := by
    refine Eq.trans ?_ (vrow i)
    apply sum_congr rfl
    intro k _
    by_cases h : k=0 <;> simp [h]
  have hv := vtel j
  rw [sum_sub_distrib] at hv
  rw [h₁,h₂,h₃,hv] at hx
  linarith only [hx]

theorem xLast (i j : ℕ) :
    (∑ k ∈ range i, b k j) = (∑ k ∈ range (i-1), b k j)+left i j := by
  cases i with
  | zero => simp [left]
  | succ i => rw [Nat.add_sub_cancel,left,sum_range_succ]

theorem yLast (i j : ℕ) :
    (∑ l ∈ range j, b i l) = (∑ l ∈ range (j-1), b i l)+right i j := by
  cases j with
  | zero => simp [right]
  | succ j => rw [Nat.add_sub_cancel,right,sum_range_succ]

theorem flux {i j : ℕ} (h : 0 < i+j) :
    (i:ℝ)*left i j + (j:ℝ)*right i j =
      tilt*(1+(∑ k ∈ range (i-1), b k j)-(∑ l ∈ range (j-1), b i l)) := by
  have hx := rectangle i j
  rw [xLast i j,yLast i j,sum_range_succ u] at hx
  rw [coefficient]
  linear_combination -tilt * hx + tilt * diagonal h - v j * base i

#print axioms corrected
#print axioms vtel
#print axioms rectangle
#print axioms xLast
#print axioms yLast
#print axioms flux
end EHReflect.Fractional
