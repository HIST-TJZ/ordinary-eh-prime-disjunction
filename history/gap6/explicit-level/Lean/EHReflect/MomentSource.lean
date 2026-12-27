import EHReflect.MomentControl
import EHReflect.Rotate

/-! The marked error is the exact source for the unmarked density. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

theorem fork_perm {i : ℕ} {t : Parts} (hi : i < t.length) (x : ℝ) :
    (fork i x t).Perm (x :: (t.getD i 0 - x) :: skipAt i t) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    cases t with
    | nil => simp at hi
    | cons y l =>
      simp only [fork_cons,List.getD_cons_succ,skip_next]
      exact ((ih (by simpa using hi : i < l.length)).cons y).trans
        ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons x))

namespace Moments

def error (f : Parts → ℝ) : Parts → ℝ := defect 0 f

theorem AllTests.error_test {f : Parts → ℝ} (hf : AllTests f) (n : ℕ) :
    STest (n+1) (error f) :=
  ((hf (n+2)).branch_test (show 0 < n+1 by omega)).sub ((hf _).mark_test 0)

theorem AllTests.error_all {f : Parts → ℝ} (hf : AllTests f) : AllTests (error f) := by
  rintro (_|n)
  · refine ⟨(branch_meas (hf 0).meas _).sub (((hf 0).mark_test _).meas),0,le_rfl,?_⟩
    intro t ht _
    rw [List.eq_nil_of_length_eq_zero ht]
    simp [error,defect,branch,mark]
  exact hf.error_test n

theorem bring_error {f : Parts → ℝ} (hf : SymmetricTest f)
    {i : ℕ} {t : Parts} (hi : i < t.length) :
    error f (bring i t) = defect i f t := by
  have h₁ : mark 0 f (bring i t) = mark i f t := by
    rw [mark,mark,hf _ _ (bring_perm hi)]
    simp only [bring,List.getD_cons_zero]
  have h₂ : branch 0 f (bring i t) = branch i f t := by
    rw [bring,branch_zero,branch]
    apply intervalIntegral.integral_congr
    intro x _
    exact hf _ _ (fork_perm hi x).symm
  exact congrArg₂ (· - ·) h₂ h₁

theorem mon_skip (l r : Word) (n : ℕ) (t : Parts) :
    mon (reduced l r n) t = term n (t.getD l.length 0) * mon (l++r) (skipAt l.length t) := by
  induction l generalizing t with
  | nil => rfl
  | cons j l ih =>
    change term j (t.getD 0 0) * mon (reduced l r n) t.tail =
      term n (t.getD (l.length+1) 0) * mon (j::l++r) (t.getD 0 0 :: skipAt l.length t.tail)
    rw [ih,show t.tail.getD l.length 0 = t.getD (l.length+1) 0 by cases t <;> simp,
      List.cons_append,mon_cons]
    ring

theorem raw_error {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (l r : Word) (n : ℕ) :
    raw (error f) (n::(l++r)) =
      ∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1 := by
  have h₁ : (n::(l++r)).length = l.length+r.length+1 := by simp
  have h₂ : STest (l.length+r.length+1) (mon (n::(l++r))) := by
    rw [← h₁]; exact mon_test _
  have he := bring_ok (Nat.le_add_right l.length r.length) 1 zero_le_one le_rfl _
    (h₂.mul (hf.error_test _))
  rw [raw,h₁,Nat.add_sub_cancel,← he]
  apply integral_congr_ae
  filter_upwards [simplex_ae (l.length+r.length) 1] with t ht
  rw [bring_error hs (show l.length < t.length by omega),bring,mon_cons,mon_skip]

theorem integral_source {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (N : ℕ) : Source (integralMom f) (integralMom (error f)) N := by
  intro l r n _
  have he : weight (reduced l r n) = weight (n::(l++r)) := by
    unfold weight
    have hg : grade (reduced l r n) = grade (n::(l++r)) := by
      simp only [grade,reduced,List.sum_append,List.sum_cons,List.length_append,List.length_cons]
      omega
    rw [hg]
  rw [split_gap_integral hf,weight_step,he,integralMom,raw_error hf hs,mul_assoc]

theorem integral_interior {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : Pointwise (error f) δ)
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 4*(grade w:ℝ)^4*δ := by
  have h := interior_stability (mul_nonneg (Nat.cast_nonneg (grade w)) hδ)
    (hf.mass _) (integral_source hf hs _) (hd.control hf.error_all hδ _) w hw le_rfl hp
  rw [value_single] at h
  exact h.trans_eq (by ring)

#print axioms integral_source
#print axioms integral_interior
end Moments
end EHReflect
