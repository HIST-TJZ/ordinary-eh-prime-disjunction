import EHReflect.WindowEnd
import EHReflect.PathScales

/-! A single parameter gives O(1/m) simultaneously for the endpoint and
for every fixed interior moment, including the switched orientation. -/
noncomputable section
namespace EHReflect.Path
open Moments MeasureTheory Filter Set

theorem reflected_interval {d : ℝ} (hd : 0 ≤ d) (hd' : 2*d ≤ 1) (f : Parts → ℝ) :
    testIntegral f 1 [] d (fun _ => 1) = ∫ x in d..2*d, f [x,1-x] - f [1-x,x] := by
  have he : (fun x => window d (fun _ => 1) x * skew f 1 [] x) =
      (Ioc d (2*d)).indicator (fun x => f [x,1-x] - f [1-x,x]) := by
    funext x
    by_cases hx : x ∈ Ioc d (2*d)
    · rw [window_mem hx,one_mul,indicator_of_mem hx]; rfl
    · rw [window_out hd hx,zero_mul,indicator_of_not_mem hx]
  rw [testIntegral,he,intervalIntegral.integral_of_le zero_le_one,integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hd hd'),
    intervalIntegral.integral_of_le (by linarith : d ≤ 2*d)]

theorem last_cost {C b d : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b) (hd : 0 < d) :
    2*(d*(10*C)*√b)/√(2*d) ≤ 20*C*d*√(b/d) := by
  have he := Real.sqrt_le_sqrt (show d ≤ 2*d by linarith)
  rw [Real.sqrt_div hb]
  refine (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hd) he).trans_eq ?_
  ring

theorem interval_endpoint {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    |∫ x in band m..2*band m, error f [x,1-x] - error f [1-x,x]| ≤
      1820*C*rad m*band m := by
  have hp := band_pos hm
  have hr := rad_pos hm
  have h := strong_empty hf hs (width_pos hm) hC he hd
  have hu := h.window_bound hf.error_all (error_tail hs) (width_pos hm) (width_band hm)
    hC hr (degree_pos hm) rise_one
  rw [reflected_interval hp.le (by linarith [band_limit hm])] at hu
  have h₁ := mul_le_mul_of_nonneg_left (short_cost hm hC) hp.le
  have h₂ := last_cost hC (width_pos hm).le hp
  rw [sqrt_relative hm] at h₂
  have hh : rad m^7 ≤ rad m :=
    (pow_le_pow_of_le_one hr.le (rad_one hm) (show 1 ≤ 7 by decide)).trans_eq (pow_one _)
  have h₃ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 20*C*band m by positivity)
  linarith only [hu,h₁,h₂,h₃]

theorem normalized_endpoint {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m)) :
    |(∫ x in band m..2*band m, error f [x,1-x] - error f [1-x,x])/switchWindow (band m)| ≤
      2500*C*rad m := by
  have hp := band_pos hm
  have hr := rad_pos hm
  have hu := interval_endpoint hm hf hs hC he hd
  obtain ⟨hJ,hJ',_⟩ := switchWindow_bounds hp (band_limit hm)
  rw [abs_div,abs_of_pos hJ,div_le_iff₀ hJ]
  have hh := mul_le_mul_of_nonneg_left hJ' (show 0 ≤ 2500*C*rad m by positivity)
  linarith only [hu,hh,show 0 ≤ C*rad m*band m by positivity]

theorem switched_moment {m : ℕ} (hm : 2 ≤ m) {C : ℝ} {f : Parts → ℝ}
    (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C*ratio m^2))
    (hd : Almost (fun t => |error (error f) t| ≤ C*ratio m^2*width m))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w) :
    |integralMom f w - f [1]| ≤ 16*(grade w:ℝ)^4*C*rad m := by
  have h := interior_explicit hf hs (width_pos hm) (width_one hm) (by positivity) he hd hw hp
  have hu := mul_le_mul_of_nonneg_left (sqrt_ratio_sq hm)
    (show 0 ≤ 16*(grade w:ℝ)^4*C by positivity)
  linarith only [h,hu]

#print axioms normalized_endpoint
#print axioms switched_moment
end EHReflect.Path
