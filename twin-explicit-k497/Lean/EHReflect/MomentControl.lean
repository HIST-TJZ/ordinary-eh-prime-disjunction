import EHReflect.MergeMoment

/-! Actual simplex moments of the constant density and pointwise error propagation. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset

def unitDensity (_ : Parts) : ℝ := 1

theorem unit_all : AllTests unitDensity := fun n => STest.const n 1

theorem unit_defect (i : ℕ) (t : Parts) : defect i unitDensity t = 0 := by
  simp only [defect,branch,unitDensity,intervalIntegral.integral_const,mark,smul_eq_mul]
  simp

theorem unit_ctrl (N : ℕ) : Controlled (integralMom unitDensity) N 0 := by
  apply controlled_of_splits (unit_all.mass N)
  intro l r n _
  rw [split_gap_integral unit_all]
  simp [unit_defect]

theorem value_single (f : Parts → ℝ) : integralMom f [0] = f [1] := by
  change integralMom f (zeros (0+1)) = _
  rw [integralMom,zeros_weight,zeros_raw,simplex_atom zero_lt_one,integral_dirac]
  simp

theorem unit_moment {w : Word} (hw : 0 < w.length) :
    integralMom unitDensity w = 1 := by
  have h := uniform_stability le_rfl (unit_ctrl (grade w)) w hw le_rfl
  rw [value_single,unitDensity,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

theorem weight_step (l r : Word) (n : ℕ) :
    weight (parent l r n) / ((n:ℝ)+1) = coeff l r n * weight (reduced l r n) := by
  have he : grade (parent l r n) = grade (reduced l r n)+1 := by
    simp only [grade,parent,reduced,List.sum_append,List.sum_cons,List.length_append,List.length_cons]
    omega
  have hp : 1 ≤ grade (reduced l r n) := by unfold grade; rw [red_len]; omega
  have hh : (grade (reduced l r n)).factorial =
      grade (reduced l r n) * (grade (reduced l r n)-1).factorial := by
    simpa [Nat.sub_add_cancel hp] using Nat.factorial_succ (grade (reduced l r n)-1)
  unfold coeff weight
  rw [he,Nat.add_sub_cancel,hh,Nat.cast_mul,Nat.cast_succ]
  ring

def Pointwise (f : Parts → ℝ) (δ : ℝ) : Prop :=
  ∀ k i, i ≤ k → ∀ᵐ t ∂simplex k 1, |defect i f t| ≤ δ

theorem gap_bound {f : Parts → ℝ} (hf : AllTests f) {δ : ℝ} (hδ : 0 ≤ δ) (h : Pointwise f δ)
    (l r : Word) (n N : ℕ) (hn : grade (parent l r n) ≤ N) :
    |splitGap (integralMom f) l r n| ≤ (N:ℝ)*δ := by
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
  obtain ⟨hc,hc'⟩ := coeff_bounds _ _ _ _ hn
  have hw := (weight_pos (reduced l r n)).le
  rw [split_gap_integral hf,weight_step,abs_mul,abs_of_nonneg (mul_nonneg hc hw)]
  refine (mul_le_mul_of_nonneg_left h₃ (mul_nonneg hc hw)).trans ?_
  rw [mul_assoc,← mul_assoc (weight _),← integralMom,unit_moment (by rw [red_len];omega),one_mul]
  exact mul_le_mul_of_nonneg_right hc' hδ

theorem Pointwise.control {f : Parts → ℝ} {δ : ℝ} (h : Pointwise f δ) (hf : AllTests f)
    (hδ : 0 ≤ δ) (N : ℕ) : Controlled (integralMom f) N ((N:ℝ)*δ) :=
  controlled_of_splits (hf.mass N) fun l r n hN => gap_bound hf hδ h l r n N hN

#print axioms unit_moment
#print axioms Pointwise.control
end EHReflect.Moments
