import EHReflect.K91HProjectionSplit
import EHReflect.K91HSharpEnergy
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

theorem broadH_profile91 : ProfileTest broadH91 := by
  refine ⟨broadH_smooth91.continuous.measurable,1,by norm_num,?_⟩
  intro t ht
  rw [broadH_eq91]
  by_cases h : t≤1/5
  · rw [trim_one91 (h.trans (by norm_num)),sub_self,zero_mul,abs_zero]
    norm_num
  · have hh : broadHi91≤t := (by norm_num [broadHi91] : broadHi91≤1/5).trans (le_of_not_ge h)
    rw [broadK91,broadMixed_zero91 hh,sub_zero,abs_mul,abs_of_nonneg (sub_nonneg.mpr (trim_bounds91 t).2),
      abs_of_nonneg (show 0≤broadG91 t from Real.exp_nonneg _)]
    apply mul_le_one₀ (by linarith [(trim_bounds91 t).1]) (show 0≤broadG91 t from Real.exp_nonneg _)
    unfold broadG91
    exact Real.exp_le_one_iff.mpr (by linarith)

theorem broadH_raw_actual91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched hD91).eval (hRaw91 broadH91)≤17/100000 := by
  have H := h_projection91 he hS hX broadH_profile91 broadH_smooth91.continuous
    (fun x=>(broadH_smooth91.differentiable (by simp) x).hasDerivAt)
    (broadH_smooth91.continuous_deriv (by simp)) (eps:=1/10^7) (by positivity)
  have hE : energy 1 (deriv broadH91)≤167/10^12 := broadHEnergySharp91
  have hnum : (17/hWidth91)*(167/10^12)+1/10^7≤(17:ℝ)/100000 := by
    norm_num [hWidth91,hRho91]
  exact H.mono fun i hi=>hi.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hE (by positivity)) _).trans hnum)
#print axioms broadH_raw_actual91
end EHReflect.Arithmetic.Frozen91
