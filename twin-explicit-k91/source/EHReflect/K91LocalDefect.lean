import EHReflect.K91TailBound
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset MeasureTheory Set Filter
def LocalPoint91 (f : Parts → ℝ) (δ : ℝ) (N : ℕ) : Prop :=
  ∀ k i : ℕ, i≤k → k+1≤N → ∀ᵐ t ∂simplex k 1, |defect i f t|≤δ
theorem one_gapLocal91 {f : Parts → ℝ} (hf : AllTests f) {δ : ℝ} {N : ℕ} (h : LocalPoint91 f δ N)
    (l r : Word) (n : ℕ) (hn : grade (parent l r n) ≤ N) :
    |splitGap (integralMom f) l r n| ≤ coeff l r n*δ := by
  have hlen : l.length+r.length+1≤N := by change grade (node l r (n+1)) ≤ N at hn; rw [node_grade] at hn; simp only [grade] at hn; omega
  have h₁ := defect_int hf l r n
  have h₂ := (reduced_test l r n).integrable (s:=1) le_rfl
  have h₃ : |∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1| ≤
      raw unitDensity (reduced l r n) * δ := by
    simp only [raw,unitDensity,mul_one,red_len,Nat.add_sub_cancel,← integral_mul_const]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae h₁.abs (h₂.mul_const _)
    filter_upwards [simplex_box (l.length+r.length) (s:=1) le_rfl,
      h _ _ (Nat.le_add_right l.length r.length) hlen] with t ht hd
    have hm := (mon_bounds (reduced l r n) ht.2).1
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hd hm
  obtain ⟨hc,_⟩ := coeff_bounds _ _ _ _ hn
  have hw := (weight_pos (reduced l r n)).le
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc hw)]
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc hw)).trans ?_
  rw [mul_assoc,← mul_assoc (weight _),← integralMom,unit_moment (by rw [red_len];omega),one_mul]

theorem bound_firstLocal91 {f : Parts → ℝ} (hf : AllTests f)
    {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) (hd : LocalPoint91 f δ N) :
    Bounded (integralMom f) N ((N:ℝ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    exact scale hg (one_gapLocal91 hf hd l r n hg) hδ


#print axioms bound_firstLocal91
end EHReflect.Moments.Coupled
