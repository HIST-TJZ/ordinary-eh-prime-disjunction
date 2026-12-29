import EHReflect.TwoLimits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Weighted Hölder with powers (1/2,1/3,1/6) proved over ℝ with integer powers.
The extra tilts absorb the rank factor in the one-column bounds.
-/

noncomputable section
namespace EHReflect
open MeasureTheory Finset

theorem sixth_power_AMGM {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t^6 ≤ a^3*b^2*c) : 6*t ≤ 3*a + 2*b + c := by
  have h₁ : 27*b^2*c ≤ (2*b+c)^3 := by
    have hp := mul_nonneg (sq_nonneg (b-c)) (show 0 ≤ 8*b+c by positivity)
    linarith only [hp]
  have h₂ : 12*a*(2*b+c) ≤ (3*a+2*b+c)^2 := by
    linarith only [sq_nonneg (3*a-2*b-c)]
  apply le_of_pow_le_pow_left₀ (by decide : 6 ≠ (0:ℕ)) (by positivity)
  calc
    (6*t)^6 = 6^6 * t^6 := mul_pow _ _ _
    _ ≤ 6^6 * (a^3*b^2*c) := by gcongr
    _ = (12*a)^3 * (27*b^2*c) := by ring
    _ ≤ (12*a)^3 * (2*b+c)^3 := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ = (12*a*(2*b+c))^3 := by ring
    _ ≤ ((3*a+2*b+c)^2)^3 := pow_le_pow_left₀ (by positivity) h₂ 3
    _ = (3*a+2*b+c)^6 := by ring

theorem exact_tilts : (1:ℝ) < (37/50)^3*(79/50)^2 ∧
    (37:ℝ)/50 < 3/4 ∧ (79:ℝ)/50 < 8/5 := by norm_num

def tiltSq (r : ℕ) (x : ℝ) : ℝ := (37/50:ℝ)^r * x^2
def tiltMass (r : ℕ) : ℝ := (79/50:ℝ)^r

theorem mixed_AMGM {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a^3*b^2*c ≤ d^6) (r : ℕ) (x y : ℝ) :
    6 / d * ‖x*y‖ ≤ 3 * (tiltSq r x / a) + 2 * (tiltMass r / b) + y^6/c := by
  have hnn : 0 ≤ tiltSq r x := by unfold tiltSq; positivity
  have hnm : 0 < tiltMass r := by unfold tiltMass; positivity
  have hm : (‖x*y‖)^6 ≤ (tiltSq r x)^3*(tiltMass r)^2*y^6 := by
    have ht : (1:ℝ) ≤ ((37/50)^3*(79/50)^2)^r := one_le_pow₀ exact_tilts.1.le
    rw [Real.norm_eq_abs, ← abs_pow, abs_of_nonneg (by positivity : 0 ≤ (x*y)^6)]
    calc
      _ ≤ ((37/50:ℝ)^3*(79/50)^2)^r * (x*y)^6 :=
        le_mul_of_one_le_left (by positivity) ht
      _ = _ := by
        unfold tiltSq tiltMass
        rw [mul_pow, pow_right_comm (37/50:ℝ) 3 r, pow_right_comm (79/50:ℝ) 2 r]
        ring
  rw [div_mul_eq_mul_div, mul_div_assoc]
  apply sixth_power_AMGM (by positivity) (by positivity) (by positivity)
  rw [div_pow, div_pow, div_pow, div_mul_div_comm, div_mul_div_comm]
  exact div_le_div₀ (by positivity) hm (by positivity) hs

variable {Ω : Type*} [MeasurableSpace Ω]

theorem holder_integral (μ : Measure Ω) (r : Ω → ℕ) (x y : Ω → ℝ)
    {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a^3*b^2*c ≤ d^6)
    (hi : Integrable (fun w => x w * y w) μ)
    (hi₁ : Integrable (fun w => tiltSq (r w) (x w)) μ)
    (hi₂ : Integrable (fun w => tiltMass (r w)) μ)
    (hi₃ : Integrable (fun w => y w^6) μ)
    (h₁ : (∫ w, tiltSq (r w) (x w) ∂μ) ≤ a)
    (h₂ : (∫ w, tiltMass (r w) ∂μ) ≤ b)
    (h₃ : (∫ w, y w^6 ∂μ) ≤ c) :
    (∫ w, ‖x w * y w‖ ∂μ) ≤ d := by
  have hh := integral_mono (hi.norm.const_mul (6/d))
    ((((hi₁.div_const a).const_mul 3).add ((hi₂.div_const b).const_mul 2)).add
      (hi₃.div_const c)) (fun w => mixed_AMGM ha hb hc hs (r w) (x w) (y w))
  simp only [Pi.add_apply] at hh
  have hi₁₂ : Integrable (fun w => 3 * (tiltSq (r w) (x w) / a) +
      2 * (tiltMass (r w) / b)) μ := ((hi₁.div_const a).const_mul 3).add
      ((hi₂.div_const b).const_mul 2)
  rw [integral_const_mul, integral_add hi₁₂ (hi₃.div_const c)] at hh
  rw [integral_add ((hi₁.div_const a).const_mul 3) ((hi₂.div_const b).const_mul 2),
    integral_const_mul, integral_const_mul, integral_div, integral_div, integral_div] at hh
  have h₁' := (div_le_one ha).mpr h₁
  have h₂' := (div_le_one hb).mpr h₂
  have h₃' := (div_le_one hc).mpr h₃
  have hl : 6/d * (∫ w, ‖x w * y w‖ ∂μ) ≤ 6 := by linarith only [hh,h₁',h₂',h₃']
  rw [div_mul_eq_mul_div, div_le_iff₀ hd] at hl
  linarith only [hl]

#print axioms holder_integral
end EHReflect
