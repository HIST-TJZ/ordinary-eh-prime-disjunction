import EHReflect.K224MomentGap
namespace EHReflect.Moments
open Finset
noncomputable section

theorem weight_sum (w : Word) : (∑ i∈range w.length,((w.getD i 0:ℝ)+1))=grade w := by
  induction w with
  | nil=>simp [grade]
  | cons n w ih=>
    simp only [List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,ih,grade,List.sum_cons,Nat.cast_add,Nat.cast_succ]
    ring

theorem zero_bump_count (w : Word) (i : ℕ) (h : i<w.length) :
    (wordBump w i).count 0 + (if w.getD i 0=0 then 1 else 0)=w.count 0 := by
  induction w generalizing i with
  | nil=>simp at h
  | cons n w ih=>
    cases i with
    | zero=>
      simp only [wordBump,List.count_cons,List.getD_cons_zero,beq_iff_eq,Nat.succ_ne_zero,if_false]
      by_cases hn : n=0 <;> simp [hn]
    | succ i=>
      simp only [wordBump,List.count_cons,List.getD_cons_succ,beq_iff_eq]
      have hi := ih i (by simpa using h)
      by_cases hn : n=0
      · simp only [hn,if_true];omega
      · simp only [hn,if_false,Nat.add_zero];exact hi

theorem zero_weighted (w : Word) :
    (∑ i∈range w.length,if w.getD i 0=0 then (1:ℝ) else 0) = w.count 0 := by
  induction w with
  | nil=>simp
  | cons n w ih=>
    simp only [List.length_cons,sum_range_succ',List.getD_cons_succ,List.getD_cons_zero,ih,List.count_cons,beq_iff_eq]
    by_cases hn : n=0 <;> simp [hn]

theorem face_weight_sum (w : Word) :
    (∑ i∈range w.length,((w.getD i 0:ℝ)+1)*face (wordBump w i))=(grade w:ℝ)*face w := by
  have h (i : ℕ) (hi : i∈range w.length) :
      ((w.getD i 0:ℝ)+1)*face (wordBump w i) =
      ((grade w:ℝ)/2)*(((w.getD i 0:ℝ)+1)*(w.count 0:ℝ) - (if w.getD i 0=0 then 1 else 0)) := by
    have hh := zero_bump_count w i (mem_range.mp hi)
    have hr : ((wordBump w i).count 0:ℝ) + (if w.getD i 0=0 then (1:ℝ) else 0) = (w.count 0:ℝ) := by exact_mod_cast hh
    rw [face,bump_grade (mem_range.mp hi)]
    rw [Nat.cast_succ]
    by_cases ht : w.getD i 0=0
    · simp only [ht,if_true,Nat.cast_zero,zero_add] at hr ⊢;linear_combination (grade w:ℝ)/2 * hr
    · simp only [ht,if_false,add_zero,sub_zero] at hr ⊢;rw [←hr];ring
  rw [sum_congr rfl h,←mul_sum,sum_sub_distrib,←sum_mul,weight_sum,zero_weighted]
  unfold face
  ring

theorem centeredF_mass {f : Parts→ℝ} (hf : AllTests f) (w : Word) (hw : 0<w.length) :
    (∑ i∈range w.length,((w.getD i 0:ℝ)+1)*centerF f (wordBump w i))=(grade w:ℝ)*centerF f w := by
  unfold centerF
  simp_rw [mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,←sum_mul,generalized_moment_mass hf hw,weight_sum]
  have h : (∑ i∈range w.length, (↑(w.getD i 0)+1)*(integralMom (error f) [0]*face (wordBump w i))) =
      integralMom (error f) [0]*(∑ i∈range w.length, (↑(w.getD i 0)+1)*face (wordBump w i)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    ring
  rw [h,face_weight_sum]
  ring

theorem centeredE_mass {f : Parts→ℝ} (hf : AllTests f) (w : Word) (hw : 0<w.length) :
    (∑ i∈range w.length,((w.getD i 0:ℝ)+1)*centerE f (wordBump w i))=(grade w:ℝ)*centerE f w := by
  unfold centerE
  simp_rw [mul_sub]
  rw [sum_sub_distrib,←sum_mul,generalized_moment_mass hf.error_all hw,weight_sum]

#print axioms centeredF_mass
#print axioms centeredE_mass
end
end EHReflect.Moments
