import EHReflect.HybridTaperD91
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution Interval
open Resolution.Base224 (ε ε_pos)
open Resolution.BaseBump224 (κ κ_int κ_mass κ_zero κ_compact κ_smooth)

theorem κd_zero {x : ℝ} (hx : ε < |x|) : deriv κ x=0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq
  have h : ∀ᶠ y in 𝓝 x, ε < |y| := continuous_abs.continuousAt.eventually (lt_mem_nhds hx)
  exact h.mono fun y hy=>κ_zero hy.le

theorem conv_interval {f g : ℝ→ℝ} (hg : ∀ y,1 ≤ |y| → g y=0) (x : ℝ) :
    (f ⋆ g) x=∫ t in (x-1)..(x+1),f t*g (x-t) := by
  change (∫ t,f t*g (x-t))=_
  rw [intervalIntegral.integral_of_le (show x-1≤x+1 by linarith),← integral_Icc_eq_integral_Ioc]
  rw [← integral_indicator measurableSet_Icc]
  apply congrArg (fun F : ℝ→ℝ=>∫ t,F t)
  funext t
  by_cases ht : t∈Icc (x-1) (x+1)
  · rw [indicator_of_mem ht]
  · rw [indicator_of_not_mem ht]
    have h' : 1≤|x-t| := by
      by_contra! h
      exact ht ⟨by linarith only [(abs_lt.mp h).2],by linarith only [(abs_lt.mp h).1]⟩
    rw [hg _ h',mul_zero]

theorem κ_far (x : ℝ) (hx : 1 ≤ |x|) : κ x=0 :=
  κ_zero ((by norm_num [ε] : ε≤1).trans hx)
theorem κd_far (x : ℝ) (hx : 1 ≤ |x|) : deriv κ x=0 :=
  κd_zero ((by norm_num [ε] : ε<1).trans_le hx)

theorem conv_deriv {f f' : ℝ→ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ t,HasDerivAt f (f' t) t) :
    deriv (κ ⋆ f)=κ ⋆ f' := by
  funext x
  have h := κ_compact.hasDerivAt_convolution_left (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    (κ_smooth.of_le (by simp) : ContDiff ℝ 1 κ) hf.locallyIntegrable x
  have hx := h.deriv
  change deriv (κ ⋆ f) x=(deriv κ ⋆ f) x at hx
  rw [hx,← convolution_flip,Resolution.EvenWeak224.flip_mul,conv_interval κd_far,
    ← convolution_flip,Resolution.EvenWeak224.flip_mul,conv_interval κ_far]
  let v := fun t=>κ (x-t)
  let v' := fun t=>-(deriv κ (x-t))
  have hc : Differentiable ℝ κ := κ_smooth.differentiable (by simp)
  have hv : Continuous v := κ_smooth.continuous.comp (continuous_const.sub continuous_id)
  have hv' : Continuous v' := (κ_smooth.continuous_deriv (by simp)).neg.comp (continuous_const.sub continuous_id)
  have hdv (t : ℝ) : HasDerivAt v (v' t) t := by
    have he := ((hc (x-t)).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))
    simpa [v,v',Function.comp_def] using he
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=x-1) (b:=x+1) hf.continuousOn hv.continuousOn (fun t _=>hd t) (fun t _=>hdv t)
    (hf'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  have hv0 : v (x-1)=0 := by unfold v;apply κ_far;rw [show x-(x-1)=1 by ring,abs_one]
  have hv1 : v (x+1)=0 := by unfold v;apply κ_far;rw [show x-(x+1)= -1 by ring,abs_neg,abs_one]
  simp only [hv0,hv1,mul_zero,sub_self,zero_sub] at he
  change (∫ t in (x-1)..(x+1),f t * -deriv κ (x-t)) = -(∫ t in (x-1)..(x+1),f' t*κ (x-t)) at he
  simp_rw [mul_neg,intervalIntegral.integral_neg] at he
  exact neg_injective he

theorem taper_d : deriv taper=κ ⋆ rawD := conv_deriv raw_cont rawD_cont rawD_deriv
theorem taper_dd : deriv (deriv taper)=κ ⋆ rawDD := by
  rw [taper_d]
  exact conv_deriv rawD_cont rawDD_cont rawDD_deriv

#print axioms taper_dd
end EHReflect.Arithmetic.Hybrid91
