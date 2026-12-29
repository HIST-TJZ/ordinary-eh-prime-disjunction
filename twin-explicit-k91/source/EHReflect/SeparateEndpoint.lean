import EHReflect.SeparateCost

/-! The short interval and the Volterra part share the same square root of the relative width. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Moments.Balanced

variable {m z I : ℕ} {C : ℝ} {f : Parts → ℝ}

theorem endpoint (h : Depth (2^m)) (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hrat : 50*z+2*I=64*m) (hf : AllTests f) (hs : SymmetricTest f)
    (hC : 0 ≤ C) (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width (2^m))) :
    |(∫ x in band (2^z)..2*band (2^z), error f [x,1-x] - error f [1-x,x])/switchWindow (band (2^z))| ≤
      128*C*charge*Four.dy I := by
  have hz' := pairGe hz
  have hp := band_pos hz'
  have hr := Four.dy_pos I
  have hc := charge_pos
  have hw := width_pos hm
  have hu := window_bound (h.flat hm hf hs hC he hd) hf.error_all (error_tail hs)
    hw (liftWidth hrat hz) hC (mul_nonneg (mul_nonneg hc.le hC) hw.le) (n:=2^I) (by positivity) rise_one
  rw [reflected_interval hp.le (by linarith [band_limit hz'])] at hu
  have h₁ := mul_le_mul_of_nonneg_left (cutCost (ratioStep hrat) hC) hp.le
  have h₂ := last_cost hC hw.le hp
  rw [ratioStep hrat,Real.sqrt_sq hr.le] at h₂
  have h₃ := mul_le_mul_of_nonneg_right charge_ge (show 0 ≤ C*Four.dy I*band (2^z) by positivity)
  have h₄ : 0 ≤ C*charge*Four.dy I*band (2^z) := by positivity
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp (band_limit hz')
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  have hh := mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 128*C*charge*Four.dy I by positivity)
  linarith only [hu,h₁,h₂,h₃,h₄,hh]


#print axioms endpoint
end EHReflect.Resolution.Separate
