import EHReflect.K497K1GridBase
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

theorem outer_rect_integrable {g : ℝ→ℝ} (hc : Continuous (Function.uncurry (pairKernel g)))
    {a b c d : ℝ} (hab : a≤b) (hcd : c≤d) :
    IntervalIntegrable (fun x=>∫ y in c..d,pairKernel g x y) volume a b := by
  have hi : Integrable (Function.uncurry (pairKernel g)) ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  simp_rw [← int_Icc hcd]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi.integral_prod_left

theorem outer_tri_integrable {g : ℝ→ℝ} (hc : Continuous (Function.uncurry (pairKernel g)))
    {a b : ℝ} (hab : a≤b) : IntervalIntegrable (fun x=>∫ y in x..b,pairKernel g x y) volume a b := by
  let f := fun x y : ℝ=>pairKernel g (x+a) (y+a)
  have hfc : Continuous (Function.uncurry f) := hc.comp ((continuous_fst.add continuous_const).prodMk (continuous_snd.add continuous_const))
  have hh := (tri_order (sub_nonneg.mpr hab) (box_continuous hfc)).1
  have ht := hh.comp_add_right (-a)
  have he (x : ℝ) : (∫ y in x+-a..b-a, f (x+-a) y)=∫ y in x..b,pairKernel g x y := by
    unfold f
    rw [show x+-a+a=x by ring]
    rw [intervalIntegral.integral_comp_add_right (f:=fun y=>pairKernel g x y)]
    ring_nf
  simp only [sub_eq_add_neg,neg_neg,zero_add,add_assoc,neg_add_cancel,add_zero] at ht
  convert ht using 1
  funext x
  exact (he x).symm

theorem inner_diag_bound {g : ℝ→ℝ} {B : ℝ} (hB : 0≤B)
    (hLip : ∀ x y,|g x-g y|≤B*|x-y|)
    (hc : Continuous (Function.uncurry (pairKernel g)))
    {a b : ℝ} (hab : a≤b) :
    (∫ x in a..b,∫ y in x..b,pairKernel g x y)≤B^2*(b-a)^3/6 := by
  have hp (x : ℝ) (hx : x∈Icc a b) :
      (∫ y in x..b,pairKernel g x y)≤B^2*(b-x)^2/2 := by
    have hf : Continuous (pairKernel g x) := hc.comp (continuous_const.prodMk continuous_id)
    have hG : Continuous (fun y:ℝ=>B^2*(y-x)) := by fun_prop
    have hm := intervalIntegral.integral_mono_on (μ:=volume) hx.2 (hf.intervalIntegrable x b) (hG.intervalIntegrable x b)
      (fun y hy=>by
        have h := (le_abs_self (pairKernel g x y)).trans (pairKernel_abs hB hLip x y)
        rwa [abs_of_nonneg (sub_nonneg.mpr hy.1)] at h)
    rw [intervalIntegral.integral_const_mul] at hm
    have he := intervalIntegral.integral_comp_add_right (f:=fun y:ℝ=>y) (a:=x) (b:=b) (-x)
    simp only [← sub_eq_add_neg,sub_self] at he
    rw [he,integral_id] at hm
    exact hm.trans_eq (by ring)
  have hG : Continuous (fun x:ℝ=>B^2*(b-x)^2/2) := by fun_prop
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab (outer_tri_integrable hc hab) (hG.intervalIntegrable _ _) hp
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul] at h
  have he := intervalIntegral.integral_comp_sub_left (f:=fun y:ℝ=>y^2) (a:=a) (b:=b) b
  rw [sub_self,integral_pow] at he
  norm_num at he
  rw [he] at h
  exact h.trans_eq (by ring)

#print axioms outer_rect_integrable
#print axioms outer_tri_integrable
#print axioms inner_diag_bound
end EHReflect.Resolution.K497
