import EHReflect.CoupleMove

/-! Keep the parent normalization through the unnormalized sum of split defects. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset MeasureTheory Set Filter

theorem one_gap {f : Parts → ℝ} (hf : AllTests f) {δ : ℝ} (h : Pointwise f δ)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n) ≤ N) :
    |splitGap (integralMom f) l r n| ≤ coeff l r n*δ := by
  have h₁ := defect_int hf l r n
  have h₂ := (reduced_test l r n).integrable (s:=1) le_rfl
  have h₃ : |∫ t, mon (reduced l r n) t * defect l.length f t ∂simplex (l.length+r.length) 1| ≤
      raw unitDensity (reduced l r n) * δ := by
    simp only [raw,unitDensity,mul_one,red_len,Nat.add_sub_cancel,← integral_mul_const]
    apply abs_integral_le_integral_abs.trans
    apply integral_mono_ae h₁.abs (h₂.mul_const _)
    filter_upwards [simplex_box (l.length+r.length) (s:=1) le_rfl,
      h _ _ (Nat.le_add_right l.length r.length)] with t ht hd
    have hm := (mon_bounds (reduced l r n) ht.2).1
    rw [abs_mul,abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hd hm
  obtain ⟨hc,_⟩ := coeff_bounds _ _ _ _ hn
  have hw := (weight_pos (reduced l r n)).le
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc hw)]
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc hw)).trans ?_
  rw [mul_assoc,← mul_assoc (weight _),← integralMom,unit_moment (by rw [red_len];omega),one_mul]

theorem scale {y z : ℝ} {l r : Word} {n N : ℕ}
    (hn : grade (parent l r n) ≤ N)
    (h : |y| ≤ coeff l r n * z) (hz : 0 ≤ z) :
    |((n:ℝ)+1)*y| ≤ N*z := by
  have hp : 0 < (n:ℝ)+1 := by positivity
  rw [abs_mul,abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left h hp.le).trans ?_
  rw [← mul_assoc, coeff,mul_div_cancel₀ _ hp.ne']
  apply mul_le_mul_of_nonneg_right _ hz
  exact (sub_le_self _ zero_le_one).trans (by exact_mod_cast hn)

theorem bound_first {f : Parts → ℝ} (hf : AllTests f)
    {δ : ℝ} (hδ : 0 ≤ δ) (hd : Pointwise f δ) (N : ℕ) :
    Bounded (integralMom f) N ((N:ℝ)*δ) 0 := by
  intro l r p hg
  rw [zero_mul,add_zero]
  cases p with
  | zero => rw [jump_zero,abs_zero]; positivity
  | succ n =>
    rw [jump_succ]
    exact scale hg (one_gap hf hd l r n N hg) hδ

theorem first {F : Word → ℝ} {A : ℝ} {N : ℕ} (ha : Anchor F)
    (h : Bounded F N A 0) (hA : 0 ≤ A) (w : Word) (hl : 0 < w.length) (hg : grade w ≤ N) :
    |F w-F [0]| ≤ w.length*(3*A) := by
  refine telescope ha (by positivity) (N:=N) ?_ w hl hg le_rfl
  intro z a b hgt _
  simpa only [price,zero_mul,add_zero] using compare h le_rfl [] z a b hgt

#print axioms one_gap
#print axioms scale
#print axioms bound_first
#print axioms first
end EHReflect.Moments.Coupled
