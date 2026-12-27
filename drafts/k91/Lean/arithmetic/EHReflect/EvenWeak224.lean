import EHReflect.EvenEnergyRaw224
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section
namespace EHReflect.Resolution.EvenWeak224
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution
open BaseBump224 (κ κ_int κ_compact κ_smooth)
open Base224 (raw_inner raw_zero raw_bounds)
open EvenEnergyRaw224 (q0 q1 q2 q3)
open Even224 (conv)

def cut (f : ℝ→ℝ) := (Icc (-1:ℝ) 1).indicator f

def cv (f : ℝ→ℝ) := (κ ⋆ cut f)

theorem cut_int {f : ℝ→ℝ} (hf : Continuous f) : Integrable (cut f) := by
  unfold cut
  exact (integrable_indicator_iff measurableSet_Icc).mpr (hf.locallyIntegrable.integrableOn_isCompact isCompact_Icc)

theorem raw_cut : Base224.raw=cut q0 := by
  funext x
  by_cases hx : x∈Icc (-1:ℝ) 1
  · rw [cut,indicator_of_mem hx]
    by_cases h : |x|<1
    · rw [raw_inner h]
      unfold q0
      ring
    · have hh : |x|=1 := le_antisymm (abs_le.mpr hx) (le_of_not_gt h)
      rw [raw_zero hh.ge]
      have hsq : x^2=1 := by rw [← sq_abs,hh]; norm_num
      have h4 : x^4=1 := by rw [show x^4=(x^2)^2 by ring,hsq]; norm_num
      have h6 : x^6=1 := by rw [show x^6=(x^2)^3 by ring,hsq]; norm_num
      simp [q0,hsq,h4,h6]
  · rw [cut,indicator_of_not_mem hx]
    apply raw_zero
    by_contra! hh
    exact hx ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩

theorem conv_cut : conv=cv q0 := by unfold conv cv; rw [raw_cut]

theorem cv_smooth {f : ℝ→ℝ} (hf : Continuous f) : ContDiff ℝ ∞ (cv f) := by
  exact κ_compact.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    κ_smooth (cut_int hf).locallyIntegrable

theorem cut_formula (g f : ℝ→ℝ) (x : ℝ) :
    (cut f ⋆ g) x=∫ t in (-1:ℝ)..1, f t*g (x-t) := by
  change (∫ t,cut f t*g (x-t))=_
  rw [intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),← integral_Icc_eq_integral_Ioc]
  have he : (fun t => cut f t*g (x-t))=(Icc (-1:ℝ) 1).indicator (fun t => f t*g (x-t)) := by
    funext t
    by_cases ht : t∈Icc (-1:ℝ) 1
    · simp [cut,ht]
    · simp [cut,ht]
  rw [he,integral_indicator measurableSet_Icc]

theorem flip_mul : (ContinuousLinearMap.lsmul ℝ ℝ).flip = ContinuousLinearMap.lsmul ℝ ℝ := by
  ext a b
  simp [mul_comm]

theorem cv_formula (f : ℝ→ℝ) (x : ℝ) :
    cv f x=∫ t in (-1:ℝ)..1, f t*κ (x-t) := by
  unfold cv
  rw [← convolution_flip,flip_mul]
  exact cut_formula κ f x

theorem cv_deriv {f f' : ℝ→ℝ} (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ t,HasDerivAt f (f' t) t) (h₁ : f (-1)=0) (h₂ : f 1=0) :
    deriv (cv f)=cv f' := by
  funext x
  have h := κ_compact.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (κ_smooth.of_le (by simp) : ContDiff ℝ 1 κ) (cut_int hf).locallyIntegrable x
  have hd₀ := h.deriv
  change deriv (cv f) x=(deriv κ ⋆ cut f) x at hd₀
  rw [hd₀,← convolution_flip,flip_mul,cut_formula,cv_formula]
  let v : ℝ→ℝ := fun t => κ (x-t)
  let v' : ℝ→ℝ := fun t => -(deriv κ (x-t))
  have hc : Differentiable ℝ κ := κ_smooth.differentiable (by simp)
  have hv : Continuous v := κ_smooth.continuous.comp (continuous_const.sub continuous_id)
  have hv' : Continuous v' := (κ_smooth.continuous_deriv (by simp)).neg.comp (continuous_const.sub continuous_id)
  have hdv (t : ℝ) : HasDerivAt v (v' t) t := by
    have he := ((hc (x-t)).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))
    simpa [v,v',Function.comp_def] using he
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=(-1:ℝ)) (b:=1) hf.continuousOn hv.continuousOn
    (fun t _ => hd t) (fun t _ => hdv t) (hf'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  simp only [h₁,h₂,zero_mul,sub_self,zero_sub] at he
  change (∫ t in (-1:ℝ)..1, f t * -deriv κ (x-t)) = -(∫ t in (-1:ℝ)..1, f' t*κ (x-t)) at he
  simp_rw [mul_neg,intervalIntegral.integral_neg] at he
  exact neg_injective he

theorem q0_deriv (x : ℝ) : HasDerivAt q0 (q1 x) x := by
  unfold q0 q1
  convert ((((hasDerivAt_id x).pow 6).neg.add (((hasDerivAt_id x).pow 4).const_mul 3)).sub
    (((hasDerivAt_id x).pow 2).const_mul 3)).add (hasDerivAt_const x (1:ℝ)) using 1 <;> simp <;> ring

theorem q1_deriv (x : ℝ) : HasDerivAt q1 (q2 x) x := by
  unfold q1 q2
  convert ((((hasDerivAt_id x).pow 5).const_mul (-6)).add (((hasDerivAt_id x).pow 3).const_mul 12)).sub
    ((hasDerivAt_id x).const_mul 6) using 1 <;> simp <;> ring

theorem q2_deriv (x : ℝ) : HasDerivAt q2 (q3 x) x := by
  unfold q2 q3
  convert ((((hasDerivAt_id x).pow 4).const_mul (-30)).add (((hasDerivAt_id x).pow 2).const_mul 36)).sub
    (hasDerivAt_const x (6:ℝ)) using 1 <;> simp <;> ring

theorem q0_cont : Continuous q0 := continuous_iff_continuousAt.mpr fun x => (q0_deriv x).continuousAt
theorem q1_cont : Continuous q1 := continuous_iff_continuousAt.mpr fun x => (q1_deriv x).continuousAt
theorem q2_cont : Continuous q2 := continuous_iff_continuousAt.mpr fun x => (q2_deriv x).continuousAt
theorem q3_cont : Continuous q3 := by unfold q3; fun_prop

theorem conv_d1 : deriv conv=cv q1 := by
  rw [conv_cut]
  exact cv_deriv q0_cont q1_cont q0_deriv (by norm_num [q0]) (by norm_num [q0])
theorem conv_d2 : deriv (deriv conv)=cv q2 := by
  rw [conv_d1]
  exact cv_deriv q1_cont q2_cont q1_deriv (by norm_num [q1]) (by norm_num [q1])
theorem conv_d3 : deriv (deriv (deriv conv))=cv q3 := by
  rw [conv_d2]
  exact cv_deriv q2_cont q3_cont q2_deriv (by norm_num [q2]) (by norm_num [q2])

#print axioms conv_d3
end EHReflect.Resolution.EvenWeak224
