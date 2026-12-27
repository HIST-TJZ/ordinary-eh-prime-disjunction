import EHReflect.K497TurnPoly
import EHReflect.K497BoundaryNorm599
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short ABudget Leibniz
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem profile_deriv {η : ℝ} (hη : 0<η) (x : ℝ) :
    HasDerivAt (profile η) (-deriv turn (location η x)) x := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  have he := ((hd (location η x)).hasDerivAt.comp x (loc_deriv η x)).const_mul η
  convert he using 1
  field_simp [hη.ne']
  ring

theorem profile_second {η : ℝ} (hη : 0<η) (x : ℝ) :
    deriv (deriv (profile η)) x = turnPoly (location η x-1/2)/η := by
  have he : deriv (profile η)=fun x=>-deriv turn (location η x) := funext fun x=>(profile_deriv hη x).deriv
  rw [he]
  obtain ⟨_,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  obtain ⟨hd',_⟩ := contDiff_infty_iff_deriv.mp hc
  have h := (((hd' (location η x)).hasDerivAt.comp x (loc_deriv η x))).neg
  change HasDerivAt (fun x => -deriv turn (location η x)) _ x at h
  rw [h.deriv,turnPoly_eq]
  rw [show location η x-1/2+1/2=location η x by ring]
  ring

theorem turnPoly_left {x : ℝ} (hx : x<0) : turnPoly x=0 := by
  unfold turnPoly
  rw [Radius.transition_flatL 1 x hx,Radius.transition_flatL 0 x hx]
  ring
theorem turnPoly_right {x : ℝ} (hx : 1<x) : turnPoly x=0 := by
  unfold turnPoly
  rw [Radius.transition_flatR 1 x hx,Radius.transition_flatR 0 x hx]
  ring

theorem profile_energy_exact {η : ℝ} (hη : 0<η) :
    EHReflect.energy 1 (deriv (deriv (profile η))) =
      (1/η)*(∫ x in (-1/2/η-1/2:ℝ)..(1/2/η-1/2),turnPoly x^2) := by
  unfold EHReflect.energy
  simp_rw [profile_second hη,div_pow]
  rw [intervalIntegral.integral_div]
  have hg : (fun x : ℝ =>turnPoly (location η x-1/2)^2) =
      fun x=>turnPoly ((-1/η)*x+(1/2/η-1/2))^2 := by funext x;unfold location;ring_nf
  rw [hg]
  rw [intervalIntegral.integral_comp_mul_add (f:=fun x=>turnPoly x^2) (by positivity : (-1/η:ℝ)≠0)]
  have h0 : (-1/η:ℝ)*0+(1/2/η-1/2)=1/2/η-1/2 := by ring
  have h1 : (-1/η:ℝ)*1+(1/2/η-1/2)=(-1/2/η-1/2) := by ring
  rw [h0,h1,intervalIntegral.integral_symm]
  field_simp [hη.ne']
  ring
#print axioms profile_energy_exact
end EHReflect.Resolution.K497
