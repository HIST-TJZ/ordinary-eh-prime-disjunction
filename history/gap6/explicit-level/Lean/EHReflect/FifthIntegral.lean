import EHReflect.FifthMean

/-! The interpolation bound needs one column only. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω]

theorem interpolate (μ : Measure Ω) (r : Ω → ℕ) (x y : Ω → ℝ)
    {a b c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hD : 0 < D)
    (hs : a*b^2*c^2 ≤ D^5) (hy : ∀ w, |y w| ≤ 1/2)
    (hi : Integrable (fun w => x w * y w) μ)
    (h₁ : BudgetBound μ (fun w => firstTest (r w) (x w)) a)
    (h₂ : BudgetBound μ (fun w => B (r w) (x w)) b)
    (h₃ : BudgetBound μ (fun w => massTest (r w)) c) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ D := by
  have i₁ := h₁.finite.div_const a
  have i₂ := (h₂.finite.div_const b).const_mul (2:ℝ)
  have i₃ := (h₃.finite.div_const c).const_mul (2:ℝ)
  have i₁₂ : Integrable (fun w => firstTest (r w) (x w)/a + 2*(B (r w) (x w)/b)) μ :=
    i₁.add i₂
  have hh := integral_mono (hi.norm.const_mul (5/D)) (i₁₂.add i₃)
    (fun w => scaled ha hb hc hs (r w) (x w) (y w) (hy w))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add i₁₂ i₃,integral_add i₁ i₂] at hh
  simp only [integral_const_mul,integral_div] at hh
  have h₁' := (div_le_one ha).mpr h₁.upper
  have h₂' := (div_le_one hb).mpr h₂.upper
  have h₃' := (div_le_one hc).mpr h₃.upper
  have hl : 5/D * (∫ w, ‖x w * y w‖ ∂μ) ≤ 5 :=
    by linarith only [hh,h₁',h₂',h₃']
  rw [div_mul_eq_mul_div, div_le_iff₀ hD] at hl
  linarith only [hl]

#print axioms interpolate

end EHReflect.Resolution.Fifth
