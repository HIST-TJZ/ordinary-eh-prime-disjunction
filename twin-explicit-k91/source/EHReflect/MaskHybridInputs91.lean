import EHReflect.MaskHybridFourier91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open MeasureTheory
open scoped FourierTransform Complex
set_option maxHeartbeats 100000
attribute [local irreducible] Heven

theorem Hcast_cont : Continuous (fun x : ℝ=>(Heven x:ℂ)) := Hcomplex_smooth.continuous
#print axioms Hcast_cont

theorem Hcast_int : Integrable (fun x : ℝ=>(Heven x:ℂ)) := by
  change Integrable Hcomplex
  simpa only [iteratedDeriv_zero] using Hcomplex_iter_integrable 0
#print axioms Hcast_int

theorem Hcast_fourier_int : Integrable (𝓕 (fun x : ℝ=>(Heven x:ℂ))) := by
  change Integrable (𝓕 Hcomplex)
  simpa only [iteratedDeriv_zero] using MaskFourier91.deriv_transform_integrable Hcomplex_smooth (fun j _=>Hcomplex_iter_integrable j) (j:=0) (by decide)
#print axioms Hcast_fourier_int

theorem Hcast_weight_int : Integrable (fun t=>(1+(2*Real.pi*t)^2)^3*‖𝓕 (fun x : ℝ=>(Heven x:ℂ)) t‖^2) := by
  change Integrable (fun t=>(1+(2*Real.pi*t)^2)^3*‖𝓕 Hcomplex t‖^2)
  have hi (j : ℕ) (hj : j≤3) : Integrable (fun t=>(2*Real.pi*t)^(2*j)*‖𝓕 Hcomplex t‖^2) := by
    simp_rw [←MaskFourier91.deriv_moment Hcomplex_smooth (fun i _=>Hcomplex_iter_integrable i) hj]
    exact MaskFourier91.fourier_sq_int (Hcomplex_iter_integrable j)
      (MaskFourier91.deriv_transform_integrable Hcomplex_smooth (fun i _=>Hcomplex_iter_integrable i) hj)
  convert (((hi 0 (by omega)).add ((hi 1 (by omega)).const_mul 3)).add ((hi 2 (by omega)).const_mul 3)).add (hi 3 (by omega)) using 1
  funext t
  simp only [Pi.add_apply]
  ring
#print axioms Hcast_weight_int

theorem Hcast_energy : (∫ t,(1+(2*Real.pi*t)^2)^3*‖𝓕 (fun x : ℝ=>(Heven x:ℂ)) t‖^2)≤SBound := Hcomplex_energy
#print axioms Hcast_energy
end EHReflect.Arithmetic.Hybrid91
