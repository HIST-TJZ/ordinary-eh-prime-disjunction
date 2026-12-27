import EHReflect.BetaMean

/-! Two finite projected budgets control the singleton integral. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω]

theorem interpolate (μ : Measure Ω) (r : Ω → ℕ) (x y : Ω → ℝ)
    {a c D : ℝ} (ha : 0 < a) (hc : 0 < c) (hD : 0 < D)
    (hs : a*c ≤ D^2) (hy : ∀ w, |y w| ≤ 1/2)
    (hi : Integrable (fun w => x w * y w) μ)
    (h₁ : BudgetBound μ (fun w => leftTest (r w) (x w)) a)
    (h₂ : BudgetBound μ (fun w => massTest (r w)) c) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ D := by
  have i₁ := h₁.finite.div_const a
  have i₂ := h₂.finite.div_const c
  have hh := integral_mono (hi.norm.const_mul (2/D)) (i₁.add i₂)
    (fun w => scaled ha hc hs (r w) (x w) (y w) (hy w))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul,integral_add i₁ i₂] at hh
  simp only [integral_div] at hh
  have h₁' := (div_le_one ha).mpr h₁.upper
  have h₂' := (div_le_one hc).mpr h₂.upper
  have hl : 2/D * (∫ w, ‖x w * y w‖ ∂μ) ≤ 2 := by linarith only [hh,h₁',h₂']
  rw [div_mul_eq_mul_div, div_le_iff₀ hD] at hl
  linarith only [hl]

#print axioms interpolate

end EHReflect.Resolution.Beta
