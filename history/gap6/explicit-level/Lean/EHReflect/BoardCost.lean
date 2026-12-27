import EHReflect.Inflow

/-! The exact board normalization, including the potentially varying
local density of the two reflections. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short

def scaleBudget (X : ℕ) := 3*logOne X^2*productBudget X

theorem scaleBudget_slow : Slow scaleBudget :=
  ((Slow.constant 3).mul (Slow.log.pow 2)).mul product_slow

theorem scaleBudget_nn (X : ℕ) : 0 ≤ scaleBudget X := by
  have := logOne_pos X
  unfold scaleBudget productBudget
  positivity

variable {X : ℕ} {o : Mode} {δ : ℝ}

theorem Stage.pos (h : Stage o X δ) : (0:ℝ) < X := by
  have := h.base.ge
  exact_mod_cast (show 0 < X by omega)

theorem Stage.normalized (h : Stage o X δ) :
    (board X).scale * normalVolume X 1 = (factor X)^2 := by
  have hx := h.pos
  have hc := small_pos h.base.multi
  rw [board_scale h.base.multi,normalVolume,Nat.cast_one]
  field_simp

theorem Stage.scale_le (h : Stage o X δ) : (board X).scale * X ≤ scaleBudget X := by
  have hx := h.pos
  have hc := small_pos h.base.multi
  have hw := h.base.window
  have hl := hw.log_pos
  have he : factor X ≤ logOne X :=
    (div_le_self hl.le (hw.lower.trans (D_lower hw.le))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh : (board X).scale * X = 3*(factor X)^2*(smallProduct X)⁻¹ := by
    rw [board_scale h.base.multi]
    field_simp
    ring
  rw [hh,scaleBudget]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (factor_pos hw).le he 2)
    (by norm_num)) (small_inv_le h.base.multi hw) (inv_nonneg.mpr hc.le) (by positivity)

#print axioms Stage.normalized
#print axioms Stage.scale_le
end EHReflect.Arithmetic
