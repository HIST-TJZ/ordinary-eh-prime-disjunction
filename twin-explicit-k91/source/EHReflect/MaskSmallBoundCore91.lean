import EHReflect.MaskHsmallCases91
import EHReflect.MaskHybridFourier91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set Finset
open EHReflect.Arithmetic.Hybrid91
open scoped FourierTransform Complex
set_option maxHeartbeats 200000

theorem Hsmall_bound {u b : ℝ} (hu : 0<u) (hb : 0<b) (hb' : b<1) (N j : ℕ) (hj : j≤3) :
    smallSum N u b j (fun l=>(Q (fun x=>Heven (x/b)) l)^4)≤
      (if j=0 then CH else if j=1 then CH1 else if j=2 then 16*b*CH else 264*b^2*CH) := by
  have hH : Integrable Hcomplex := by simpa using Hcomplex_iter_integrable 0
  have hF : Integrable (𝓕 Hcomplex) := by simpa using deriv_transform_integrable Hcomplex_smooth (fun k _=>Hcomplex_iter_integrable k) (j:=0) (by decide)
  have hEi := weighted_energy_int Hcomplex_smooth (fun k _=>Hcomplex_iter_integrable k)
  have h:=Hsmall_bound_abstract (H:=Heven) (S:=SBound) hu hb hb' N j hj Heven_smooth.continuous Hcomplex_smooth.continuous hH hF hEi Hcomplex_energy
  have h0 : CHgen SBound=CH := rfl
  have h1 : CH1gen SBound=CH1 := by unfold CH1gen CH1 Econst;ring
  rw [h0,h1] at h
  exact h
#print axioms Hsmall_bound
end EHReflect.MaskFourier91
