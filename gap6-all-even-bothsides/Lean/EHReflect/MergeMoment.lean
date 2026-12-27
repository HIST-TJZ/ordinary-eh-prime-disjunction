import EHReflect.MergeHead
import EHReflect.ChildPoly

/-! Exact discrepancy of a split moment, expressed as one integral. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset

def defect (i : ℕ) (f : Parts → ℝ) (l : Parts) := branch i f l - mark i f l

variable {f : Parts → ℝ} (hf : AllTests f)
include hf

theorem merged_raw (l r : Word) (n : ℕ) :
    (∑ i ∈ range (n+1), raw f (child l r n i)) =
    ∫ t, mon (reduced l r n) t * branch l.length f t ∂simplex (l.length+r.length) 1 := by
  have he := ((merged_test l r n).mul (hf _)).branch_eq
    (Nat.le_add_right l.length r.length) (s:=1) zero_le_one le_rfl
  simp only [merged_branch] at he
  simp only [mergedPoly,sum_mul] at he
  simp only [raw,kid_len,show l.length+r.length+2-1 = l.length+r.length+1 by omega]
  rw [← integral_finset_sum _ (f:=fun i t => mon (child l r n i) t * f t)
    (fun i _ => ((child_test l r n i).mul (hf _)).integrable le_rfl)]
  exact he.symm

omit hf in
theorem parent_raw (l r : Word) (n : ℕ) :
    ((n:ℝ)+1) * raw f (parent l r n) =
    ∫ t, mon (reduced l r n) t * mark l.length f t ∂simplex (l.length+r.length) 1 := by
  unfold raw
  rw [par_len,Nat.add_sub_cancel,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [mark,← mul_assoc (mon _ _),mon_parent,mul_assoc]

theorem defect_int (l r : Word) (n : ℕ) :
    Integrable (fun t => mon (reduced l r n) t * defect l.length f t)
      (simplex (l.length+r.length) 1) :=
  ((reduced_test l r n).mul (((hf (l.length+r.length+2)).branch_test (i:=l.length) (by omega)).sub
     ((hf _).mark_test _))).integrable le_rfl

theorem defect_raw (l r : Word) (n : ℕ) :
    (∑ i ∈ range (n+1), raw f (child l r n i)) - ((n:ℝ)+1) * raw f (parent l r n) =
    ∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1 := by
  have h₁ := ((reduced_test l r n).mul ((hf (l.length+r.length+2)).branch_test
    (show l.length < l.length+r.length+1 by omega))).integrable (s:=1) le_rfl
  have h₂ := ((reduced_test l r n).mul ((hf _).mark_test l.length)).integrable (s:=1) le_rfl
  rw [merged_raw hf,parent_raw,← integral_sub h₁ h₂]
  simp only [defect,mul_sub]

theorem split_gap_integral (l r : Word) (n : ℕ) :
    splitGap (integralMom f) l r n =
    weight (parent l r n) / ((n:ℝ)+1) *
      ∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1 := by
  have hw (i : ℕ) (hi : i ∈ range (n+1)) : weight (child l r n i) = weight (parent l r n) := by
    rw [weight,weight,(child_stats l r n i hi).2.2]
  rw [← defect_raw hf]
  unfold splitGap av integralMom
  rw [sum_congr rfl (fun i hi => congrArg (· * raw f (child l r n i)) (hw i hi)),← mul_sum]
  field_simp
  ring

end EHReflect.Moments
