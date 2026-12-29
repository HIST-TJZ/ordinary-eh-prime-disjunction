import EHReflect.BalanceDepth

/-! With m^7 cuts, the scaled switching endpoint now has seven powers of decay. -/
noncomputable section
namespace EHReflect.Path
open MeasureTheory Filter Set Topology Moments Moments.Balanced

variable {m : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem balanced_cost (hm : 2 ≤ m) (hC : 0 ≤ C) :
    Balanced.cost (m^7) C (charge*C*width m) (band m) ≤ 6*C*charge*rad m^7 := by
  have hp := cast_pos hm
  have hh : width m / band m = rad m ^ 14 := by
    rw [← Real.sq_sqrt (div_pos (width_pos hm) (band_pos hm)).le,sqrt_relative hm,← pow_mul]
  have hx : rad m ^ 14 * ((m:ℝ)^7) = rad m^7 := by
    unfold rad
    field_simp
    ring
  rw [Balanced.cost,Nat.cast_pow,mul_div_assoc (charge*C) (width m),hh,mul_assoc (4:ℝ) _ ((m:ℝ)^7),
    mul_assoc (charge*C),hx]
  have hz : 2*C/(m:ℝ)^7 = 2*C*rad m^7 := by rw [rad,div_pow,one_pow,← div_eq_mul_one_div]
  rw [hz]
  linarith only [mul_le_mul_of_nonneg_right charge_ge
    (show 0 ≤ C*rad m^7 from mul_nonneg hC (pow_nonneg (rad_pos hm).le _))]

theorem Depth.endpoint (h : Depth m) (hm : 2 ≤ m) (hf : AllTests f) (hs : SymmetricTest f)
    (hC : 0 ≤ C) (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    |(∫ x in band m..2*band m, error f [x,1-x] - error f [1-x,x])/switchWindow (band m)| ≤
      2500*C*charge*rad m^7 := by
  have hp := band_pos hm
  have hr := rad_pos hm
  have hc := charge_pos
  have hw := width_pos hm
  have hu := window_bound (h.flat hm hf hs hC he hd) hf.error_all (error_tail hs)
    hw (width_band hm) hC (mul_nonneg (mul_nonneg hc.le hC) hw.le) (n:=m^7) (pow_pos (by omega) 7) rise_one
  rw [reflected_interval hp.le (by linarith [band_limit hm])] at hu
  have h₁ := mul_le_mul_of_nonneg_left (balanced_cost hm hC) hp.le
  have h₂ := last_cost hC hw.le hp
  rw [sqrt_relative hm] at h₂
  have h₃ := mul_le_mul_of_nonneg_right charge_ge (show 0 ≤ C*rad m^7*band m by positivity)
  have h₄ : 0 ≤ C*charge*rad m^7*band m := by positivity
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp (band_limit hm)
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  have hh := mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2500*C*charge*rad m^7 by positivity)
  linarith only [hu,h₁,h₂,h₃,h₄,hh]

theorem Depth.interior (h : Depth m) (hm : 2 ≤ m) (hf : AllTests f) (hs : SymmetricTest f)
    (hC : 0 ≤ C) (he : Almost (fun t => |error f t| ≤ C*ratio m^2))
    (hd : Almost (fun t => |error (error f) t| ≤ C*ratio m^2*width m))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 16*(grade w:ℝ)^4*C*charge*rad m^36 := by
  have hi := h.integral hm hf hs (by positivity) he hd hw hp
  have hc := charge_pos
  have hr := rad_pos hm
  have hl : ratio m^2*width m ≤ rad m ^ 36 := by
    have heq : ratio m^2*width m = rad m ^ 36 := by
      have := cast_pos hm
      unfold ratio width rad
      field_simp
      ring
    exact heq.le
  have hx := mul_le_mul_of_nonneg_left hl (show 0 ≤ (grade w:ℝ)^4*C*charge by positivity)
  linarith only [hi,hx,show 0 ≤ (grade w:ℝ)^4*C*charge*rad m^36 by positivity]

#print axioms balanced_cost
#print axioms Depth.endpoint
#print axioms Depth.interior
end EHReflect.Path
