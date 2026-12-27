import EHReflect.K91GradeRestrict
noncomputable section
namespace EHReflect.Moments
open Finset MeasureTheory Set Filter Coupled
set_option maxHeartbeats 0

theorem correctedE_jump91 {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0≤δ) (N G : ℕ) (hGN : G≤N) (gS gD : ℝ)
    (hS : ∀ w : Word, 0<w.length → grade w=G-1 →
      |thirdS91 f w-gS|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (hD : ∀ w : Word, 2≤w.length → grade w=G-1 →
      |thirdD91 f w-gD|≤2*(N:ℝ)*δ*(w.length-1:ℕ))
    (l r : Word) (p : ℕ) (hg : grade (node l r p)=G) :
    |jump (correctedE91 f gS gD) l r p|≤2*(N:ℝ)^2*δ*((node l r p).length-1:ℕ) := by
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    have hscale : ∀ (x:ℝ), |x|≤2*(N:ℝ)*δ*((node l r (n+1)).length-1:ℕ) →
        |((n:ℝ)+1)*(coeff l r n*x)| ≤ 2*(N:ℝ)^2*δ*((node l r (n+1)).length-1:ℕ) := by
      intro x hx
      have h := scale (N:=N) (show grade (parent l r n)≤N from hg.trans_le hGN)
        (y:=coeff l r n*x) (z:=2*(N:ℝ)*δ*((node l r (n+1)).length-1:ℕ))
        (by rw [abs_mul,abs_of_nonneg (coeff_bounds l r n N (hg.trans_le hGN)).1]; exact mul_le_mul_of_nonneg_left hx (coeff_bounds l r n N (hg.trans_le hGN)).1)
        (by positivity)
      exact h.trans_eq (by ring)
    cases l with
    | nil =>
      rw [correctedE_head91 hf]
      apply hscale
      have hr : grade (n::r)=G-1 := by
        rw [←hg,node_grade]
        simp only [grade,List.length_cons,List.sum_cons,List.length_nil,List.sum_nil]
        omega
      have h := hS (n::r) (by simp) hr
      exact h
    | cons a l =>
      rw [correctedE_tail91 hf hs]
      apply hscale
      have hr : grade (a::n::(l++r))=G-1 := by
        rw [←hg,node_grade]
        simp only [grade,List.length_cons,List.sum_cons,List.length_append,List.sum_append]
        omega
      have h := hD (a::n::(l++r)) (by simp) hr
      have he : (a::n::(l++r)).length = (node (a::l) r (n+1)).length := by simp [node_len]; omega
      rwa [he] at h

#print axioms correctedE_jump91
end EHReflect.Moments
