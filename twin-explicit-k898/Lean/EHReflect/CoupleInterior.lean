import EHReflect.CoupleSecond

/-! Quadratic grade and polynomial rank dependence, without summing through the entire grade. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

theorem interior {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : Pointwise (error f) δ)
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w)
    {G : ℕ} (hu : (grade w:ℝ) ≤ 2^G) :
    |integralMom f w - f [1]| ≤
      9*(grade w:ℝ)^2*w.length*(w.length+1+4*(G:ℝ))*δ := by
  have h₁ := bound_first hf.error_all hδ hd (grade w)
  have h₂ := bound_second (anchor _) hδ (integral_source hf hs _) h₁
  have h := second (correct_anchor (anchor _) _) h₂ (by positivity) hu w hw le_rfl
  have h₀ : face [0] = 0 := by simp [face,grade]
  have h₃ : face w = 0 := by simp [face,List.count_eq_zero_of_not_mem hp]
  simp only [corrected,h₀,h₃,mul_zero,sub_zero,value_single] at h
  exact h.trans_eq (by ring)

theorem ranked {f : Parts → ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : Pointwise (error f) δ)
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w)
    {G a : ℕ} (hu : (grade w:ℝ) ≤ 2^G) (hr : w.length ≤ 2^a) (hg : G ≤ 2^a) :
    |integralMom f w - f [1]| ≤ 64*(grade w:ℝ)^2*(2^a)^2*δ := by
  refine (interior hf hs hδ hd hw hp hu).trans ?_
  have hr' : (w.length:ℝ) ≤ 2^a := by exact_mod_cast hr
  have hg' : (G:ℝ) ≤ 2^a := by exact_mod_cast hg
  have h₀ : (1:ℝ) ≤ 2^a := one_le_pow₀ (by norm_num)
  have ht : (w.length:ℝ)+1+4*G ≤ 6*2^a := by linarith only [hr',hg',h₀]
  have he := mul_le_mul hr' ht (by positivity) (by positivity)
  have hy := mul_le_mul_of_nonneg_left he (show 0 ≤ 9*(grade w:ℝ)^2 by positivity)
  apply mul_le_mul_of_nonneg_right _ hδ
  have hq : 0 ≤ (grade w:ℝ)^2*(2^a)^2 := by positivity
  linarith only [hy,hq]

#print axioms interior
#print axioms ranked
end EHReflect.Moments.Coupled
