import EHReflect.WindowSmall
import EHReflect.SwitchArithmetic

/-! One sequence of parameters. The integer controlling it is held fixed before
letting the size of the arithmetic progression increase. -/
noncomputable section
namespace EHReflect.Path
open Moments Real Filter

def rad (m : ℕ) : ℝ := 1 / (m:ℝ)
def width (m : ℕ) := rad m ^ 64
def band (m : ℕ) := rad m ^ 50
def ratio (m : ℕ) := (m:ℝ)^14
def degree (m : ℕ) := m^3

variable {m : ℕ} (hm : 2 ≤ m)
include hm

theorem cast_two : (2:ℝ) ≤ m := by exact_mod_cast hm
theorem cast_one : (1:ℝ) ≤ m := by linarith [cast_two hm]
theorem cast_pos : (0:ℝ) < m := by linarith [cast_two hm]
theorem rad_pos : 0 < rad m := one_div_pos.mpr (cast_pos hm)
theorem rad_half : rad m ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (cast_two hm)
theorem rad_one : rad m ≤ 1 := by linarith [rad_half hm]
theorem width_pos : 0 < width m := pow_pos (rad_pos hm) _
theorem band_pos : 0 < band m := pow_pos (rad_pos hm) _
theorem width_band : width m ≤ band m :=
  pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (by decide : 50 ≤ 64)
theorem band_limit : band m ≤ 1/12 := by
  have h₁ : band m ≤ rad m ^ 4 :=
    pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (by decide : 4 ≤ 50)
  exact h₁.trans ((pow_le_pow_left₀ (rad_pos hm).le (rad_half hm) 4).trans (by norm_num))

theorem width_one : width m ≤ 1 := by linarith [width_band hm,band_limit hm]
theorem ratio_one : 1 ≤ ratio m := one_le_pow₀ (cast_one hm)
theorem degree_pos : 0 < (degree m:ℝ) := by
  have := cast_pos hm
  unfold degree
  push_cast
  positivity

theorem scaled_width : width m * ratio m = band m := by
  have := cast_pos hm
  unfold width band ratio rad
  rw [div_pow,div_pow]
  field_simp
  ring

theorem sqrt_relative : √(width m / band m) = rad m ^ 7 := by
  have hp := rad_pos hm
  have he : width m / band m = (rad m^7)^2 := by
    unfold width band
    field_simp
    ring
  rw [he,sqrt_sq (by positivity)]

theorem sqrt_width : √(width m) = rad m ^ 32 := by
  have := rad_pos hm
  rw [width,show (64:ℕ) = 32*2 by decide,pow_mul,sqrt_sq (by positivity)]

theorem sqrt_ratio_sq : ratio m ^ 2 * √(width m) ≤ rad m := by
  have := cast_pos hm
  rw [sqrt_width hm]
  have h : ratio m ^ 2 * rad m ^ 32 = rad m ^ 4 := by
    unfold ratio rad
    rw [div_pow,div_pow]
    field_simp
    ring
  rw [h]
  exact (pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (show 1 ≤ 4 by decide)).trans_eq
    (pow_one _)

theorem bern_cost : bernCost (rad m) (degree m) = 3*rad m := by
  have := cast_pos hm
  unfold bernCost rad degree
  push_cast
  field_simp
  ring

theorem short_cost {C : ℝ} (hC : 0 ≤ C) :
    shortCost (degree m) (rad m) (width m) C (band m) ≤ 150*C*rad m := by
  have h := cast_pos hm
  have h₀ := rad_pos hm
  have h₁ : (degree m:ℝ) + 2 ≤ 3*(m:ℝ)^3 := by
    unfold degree
    push_cast
    linarith [one_le_pow₀ (cast_one hm) (n:=3)]
  have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
  rw [shortCost,sqrt_relative hm,bern_cost hm]
  have he : 16*(3*(m:ℝ)^3)^2*C*rad m^7 + 2*C*(3*rad m) = 150*C*rad m := by
    unfold rad
    rw [div_pow]
    field_simp
    ring
  rw [← he]
  gcongr

omit hm in
theorem rad_zero : Tendsto rad atTop (nhds 0) := by
  have he : rad = (fun n : ℕ => (n:ℝ))⁻¹ := by funext n; simp [rad]
  rw [he]
  exact (tendsto_natCast_atTop_atTop (R:=ℝ)).inv_tendsto_atTop

#print axioms short_cost
#print axioms sqrt_ratio_sq
end EHReflect.Path
