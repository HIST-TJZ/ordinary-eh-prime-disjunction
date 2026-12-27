import EHReflect.Holder16
import EHReflect.Dyadic

noncomputable section
namespace EHReflect.Four
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

theorem holder_integral (μ : Measure Ω) (r : Ω → ℕ) (x y : Ω → ℝ)
    {a b c d D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (hD : 0 < D)
    (hs : a^2*b^7*c^3*d^4 ≤ D^16)
    (hi : Integrable (fun w => x w * y w) μ)
    (h₁ : BudgetBound μ (fun w => A (r w) (x w)) a)
    (h₂ : BudgetBound μ (fun w => B (r w) (x w)) b)
    (h₃ : BudgetBound μ (fun w => C (r w)) c)
    (h₄ : BudgetBound μ (fun w => y w^4) d) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ D := by
  have i₁ := (h₁.finite.div_const a).const_mul (2:ℝ)
  have i₂ := (h₂.finite.div_const b).const_mul (7:ℝ)
  have i₃ := (h₃.finite.div_const c).const_mul (3:ℝ)
  have i₄ := (h₄.finite.div_const d).const_mul (4:ℝ)
  have i₁₂ : Integrable (fun w => 2*(A (r w) (x w)/a) + 7*(B (r w) (x w)/b)) μ :=
    i₁.add i₂
  have i₁₂₃ : Integrable (fun w => 2*(A (r w) (x w)/a) + 7*(B (r w) (x w)/b) +
      3*(C (r w)/c)) μ := i₁₂.add i₃
  have hh := integral_mono (hi.norm.const_mul (16/D)) (i₁₂₃.add i₄)
    (fun w => pay_scaled ha hb hc hd hs (r w) (x w) (y w))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_add i₁₂₃ i₄,integral_add i₁₂ i₃,integral_add i₁ i₂] at hh
  simp only [integral_const_mul,integral_div] at hh
  have h₁' := (div_le_one ha).mpr h₁.upper
  have h₂' := (div_le_one hb).mpr h₂.upper
  have h₃' := (div_le_one hc).mpr h₃.upper
  have h₄' := (div_le_one hd).mpr h₄.upper
  have hl : 16/D * (∫ w, ‖x w * y w‖ ∂μ) ≤ 16 :=
    by linarith only [hh,h₁',h₂',h₃',h₄']
  rw [div_mul_eq_mul_div, div_le_iff₀ hD] at hl
  linarith only [hl]

#print axioms holder_integral
end EHReflect.Four
