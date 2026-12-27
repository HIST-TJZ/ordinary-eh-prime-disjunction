import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact weights for the elementary four-moment interpolation. All powers
in the resulting criterion are integers. -/
noncomputable section
namespace EHReflect
open MeasureTheory

theorem amgm16 {a b c d t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : t^16 ≤ a^2*b^7*c^3*d^4) : 16*t ≤ 2*a+7*b+3*c+4*d := by
  have h := Real.geom_mean_le_arith_mean4_weighted
    (by norm_num : (0:ℝ) ≤ 2/16) (by norm_num : (0:ℝ) ≤ 7/16)
    (by norm_num : (0:ℝ) ≤ 3/16) (by norm_num : (0:ℝ) ≤ 4/16) ha hb hc hd (by norm_num)
  have h' : t ≤ a^((2:ℝ)/16) * b^((7:ℝ)/16) * c^((3:ℝ)/16) * d^((4:ℝ)/16) := by
    apply le_of_pow_le_pow_left₀ (by decide : 16 ≠ (0:ℕ)) (by positivity)
    rw [mul_pow,mul_pow,mul_pow,← Real.rpow_mul_natCast ha,← Real.rpow_mul_natCast hb,
      ← Real.rpow_mul_natCast hc,← Real.rpow_mul_natCast hd]
    rw [show (2:ℝ)/16 * ↑(16:ℕ) = ↑(2:ℕ) by norm_num,
      show (7:ℝ)/16 * ↑(16:ℕ) = ↑(7:ℕ) by norm_num,
      show (3:ℝ)/16 * ↑(16:ℕ) = ↑(3:ℕ) by norm_num,
      show (4:ℝ)/16 * ↑(16:ℕ) = ↑(4:ℕ) by norm_num,
      Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast,Real.rpow_natCast]
    exact ht
  linarith only [h'.trans h]

namespace Four

def denom (r : ℕ) : ℝ := ((r:ℝ)+1)/200
def A (r : ℕ) (x : ℝ) := (3/4:ℝ)^r * |x| / denom r
def B (r : ℕ) (x : ℝ) := x^2 / denom r
def C (r : ℕ) := (5/4:ℝ)^r / denom r

theorem den_pos (r : ℕ) : 0 < denom r := by unfold denom; positivity

theorem tilt_const : ((201:ℝ)/200)^12 < (3/4)^2*(5/4)^3 := by norm_num

theorem rank_covered (r : ℕ) : denom r ^ 12 ≤ ((3/4:ℝ)^2*(5/4)^3)^r := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/200) r
  have h₁ : denom r ≤ ((201:ℝ)/200)^r := by
    rw [show (201:ℝ)/200 = 1+1/200 by norm_num]
    exact le_trans (by unfold denom; linarith) h
  calc
    _ ≤ (((201:ℝ)/200)^r)^12 := pow_le_pow_left₀ (den_pos r).le h₁ _
    _ = (((201:ℝ)/200)^12)^r := pow_right_comm _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) tilt_const.le r

theorem tilt_pay (r : ℕ) (x y : ℝ) :
    ‖x*y‖^16 ≤ (A r x)^2*(B r x)^7*(C r)^3*(y^4)^4 := by
  have h := den_pos r
  have he : 1 ≤ ((3/4:ℝ)^2*(5/4)^3)^r / (denom r)^12 :=
    (one_le_div (by positivity)).mpr (rank_covered r)
  rw [Real.norm_eq_abs,← abs_pow,abs_of_nonneg (by positivity : 0 ≤ (x*y)^16)]
  apply (le_mul_of_one_le_left (by positivity : 0 ≤ (x*y)^16) he).trans
  apply le_of_eq
  unfold A B C
  rw [mul_pow (((3:ℝ)/4)^2), pow_right_comm (3/4:ℝ) 2 r, pow_right_comm (5/4:ℝ) 3 r,
    div_pow ((3/4:ℝ)^r * |x|) (denom r) 2, mul_pow _ |x|,sq_abs]
  field_simp
  ring

theorem pay_scaled {a b c d D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hs : a^2*b^7*c^3*d^4 ≤ D^16) (r : ℕ) (x y : ℝ) :
    16 / D * ‖x*y‖ ≤ 2*(A r x/a)+7*(B r x/b)+3*(C r/c)+4*(y^4/d) := by
  have h := den_pos r
  have h₁ : 0 ≤ A r x := by unfold A; positivity
  have h₂ : 0 ≤ B r x := by unfold B; positivity
  have h₃ : 0 ≤ C r := by unfold C; positivity
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply amgm16 (by positivity) (by positivity) (by positivity) (by positivity)
  rw [div_pow,div_pow,div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm,div_mul_div_comm]
  exact div_le_div₀ (by positivity) (tilt_pay r x y) (by positivity) hs

#print axioms pay_scaled
end Four
end EHReflect
