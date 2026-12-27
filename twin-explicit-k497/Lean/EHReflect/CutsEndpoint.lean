import EHReflect.CutsWindow
import EHReflect.PathEnd

/-! Retaining all four powers at both the shrinking window and the switched interior moments. -/
noncomputable section
namespace EHReflect.Path
open Moments MeasureTheory Filter Set

theorem cuts_cost {m : ℕ} (hm : 2 ≤ m) {C : ℝ} (hC : 0 ≤ C) :
    cutCost (m^4) (width m) C (band m) ≤ 42*C*rad m^4 := by
  have hp := cast_pos hm
  have hr := rad_pos hm
  have hy : √(((m^4:ℕ):ℝ)) = (m:ℝ)^2 := by
    rw [Nat.cast_pow,show (m:ℝ)^4 = ((m:ℝ)^2)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [cutCost,sqrt_relative hm,hy,Nat.cast_pow]
  have he : 2*C/(m:ℝ)^4 + 40*C*rad m^7*(m:ℝ)^2 =
      2*C*rad m^4+40*C*rad m^5 := by
    unfold rad
    field_simp
    ring
  rw [he]
  have hh := pow_le_pow_of_le_one hr.le (rad_one hm) (show 4 ≤ 5 by decide)
  linarith only [mul_le_mul_of_nonneg_left hh hC]

theorem retained_power {m : ℕ} (hm : 2 ≤ m) : ratio m ^ 2 * √(width m) = rad m ^ 4 := by
  have := cast_pos hm
  rw [sqrt_width hm]
  unfold ratio rad
  rw [div_pow,div_pow]
  field_simp
  ring

theorem cuts_interval {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    |∫ x in band m..2*band m, error f [x,1-x] - error f [1-x,x]| ≤
      524*C*rad m^4*band m := by
  have hp := band_pos hm
  have hr := rad_pos hm
  have h := strong_empty hf hs (width_pos hm) hC he hd
  have hu := h.cut_window hf.error_all (error_tail hs) (width_pos hm) (width_band hm)
    hC (n:=m^4) (pow_pos (by omega) 4) rise_one
  rw [reflected_interval hp.le (by linarith [band_limit hm])] at hu
  have h₁ := mul_le_mul_of_nonneg_left (cuts_cost hm hC) hp.le
  have h₂ := last_cost hC (width_pos hm).le hp
  rw [sqrt_relative hm] at h₂
  have hh : rad m^7 ≤ rad m^4 :=
    pow_le_pow_of_le_one hr.le (rad_one hm) (show 4 ≤ 7 by decide)
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 20*C*band m by positivity)
  linarith only [hu,h₁,h₂,h₃]

theorem cuts_endpoint {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    |(∫ x in band m..2*band m, error f [x,1-x] - error f [1-x,x])/switchWindow (band m)| ≤
      2500*C*rad m^4 := by
  have hp := band_pos hm
  have hr := rad_pos hm
  have hu := cuts_interval hm hf hs hC he hd
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp (band_limit hm)
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  have hh := mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2500*C*rad m^4 by positivity)
  linarith only [hu,hh,show 0 ≤ C*rad m^4*band m by positivity]

theorem cuts_moment {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C*ratio m^2))
    (hd : Almost (fun t => |error (error f) t| ≤ C*ratio m^2*width m))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 16*(grade w:ℝ)^4*C*rad m^4 := by
  have h := interior_explicit hf hs (width_pos hm) (width_one hm) (by positivity) he hd hw hp
  have hu := mul_le_mul_of_nonneg_left (retained_power hm).le
    (show 0 ≤ 16*(grade w:ℝ)^4*C by positivity)
  linarith only [h,hu]

#print axioms cuts_endpoint
#print axioms cuts_moment
end EHReflect.Path
