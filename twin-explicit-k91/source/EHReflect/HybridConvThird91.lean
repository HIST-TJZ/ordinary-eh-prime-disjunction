import EHReflect.HybridPiece91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution Interval
open Resolution.BaseBump224 (κ κ_int κ_mass κ_zero κ_compact κ_smooth)

theorem rawDD_cut : rawDD=(Icc left right).indicator taperP2 := by
  funext x
  by_cases hx : x∈Icc left right
  · rw [indicator_of_mem hx,rawDD_middle hx]
  · rw [indicator_of_not_mem hx]
    have h : x<left ∨ right<x := by
      by_cases hh : left≤x
      · exact Or.inr (lt_of_not_ge (fun h=>hx ⟨hh,h⟩))
      · exact Or.inl (lt_of_not_ge hh)
    exact h.elim (fun h=>rawDD_zero_left h.le) (fun h=>rawDD_zero_right h.le)

theorem rawDDD_cut : rawDDD=(Ioc left right).indicator taperP3 := by
  funext x
  by_cases hx : x∈Ioc left right <;> simp [rawDDD,hx]

theorem cut_formula {f g : ℝ→ℝ} (x : ℝ) :
    ((Icc left right).indicator f ⋆ g) x=∫ t in left..right,f t*g (x-t) := by
  change (∫ t,(Icc left right).indicator f t*g (x-t))=_
  rw [intervalIntegral.integral_of_le (by norm_num [left,right]),← integral_Icc_eq_integral_Ioc,← integral_indicator measurableSet_Icc]
  apply congrArg (fun F : ℝ→ℝ=>∫ t,F t)
  funext t
  by_cases ht : t∈Icc left right <;> simp [ht]

theorem cut_formula' {f g : ℝ→ℝ} (x : ℝ) :
    ((Ioc left right).indicator f ⋆ g) x=∫ t in left..right,f t*g (x-t) := by
  change (∫ t,(Ioc left right).indicator f t*g (x-t))=_
  rw [intervalIntegral.integral_of_le (by norm_num [left,right]),← integral_indicator measurableSet_Ioc]
  apply congrArg (fun F : ℝ→ℝ=>∫ t,F t)
  funext t
  by_cases ht : t∈Ioc left right <;> simp [ht]

theorem taper_ddd : deriv (deriv (deriv taper))=κ ⋆ rawDDD := by
  rw [taper_dd]
  funext x
  have h := κ_compact.hasDerivAt_convolution_left (μ:=volume) (ContinuousLinearMap.lsmul ℝ ℝ)
    (κ_smooth.of_le (by simp) : ContDiff ℝ 1 κ) rawDD_cont.locallyIntegrable x
  have hx := h.deriv
  change deriv (κ ⋆ rawDD) x=(deriv κ ⋆ rawDD) x at hx
  rw [hx,← convolution_flip,Resolution.EvenWeak224.flip_mul,rawDD_cut,cut_formula,
    ← convolution_flip,Resolution.EvenWeak224.flip_mul,rawDDD_cut,cut_formula']
  let v := fun t=>κ (x-t)
  let v' := fun t=>-(deriv κ (x-t))
  have hc : Differentiable ℝ κ := κ_smooth.differentiable (by simp)
  have hv : Continuous v := κ_smooth.continuous.comp (continuous_const.sub continuous_id)
  have hv' : Continuous v' := (κ_smooth.continuous_deriv (by simp)).neg.comp (continuous_const.sub continuous_id)
  have hdv (t : ℝ) : HasDerivAt v (v' t) t := by
    have he := ((hc (x-t)).hasDerivAt.comp t ((hasDerivAt_const t x).sub (hasDerivAt_id t)))
    simpa [v,v',Function.comp_def] using he
  have hP : Continuous taperP2 := continuous_iff_continuousAt.mpr fun x=>(P2_deriv x).continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a:=left) (b:=right) hP.continuousOn hv.continuousOn (fun t _=>P2_deriv t) (fun t _=>hdv t)
    (P3_cont.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  have h0 : taperP2 left=0 := by norm_num [taperP2,q]
  have h1 : taperP2 right=0 := by norm_num [taperP2,q,right,left,span]
  simp only [h0,h1,zero_mul,sub_self,zero_sub] at he
  change (∫ t in left..right,taperP2 t * -deriv κ (x-t)) = -(∫ t in left..right,taperP3 t*κ (x-t)) at he
  simp_rw [mul_neg,intervalIntegral.integral_neg] at he
  exact neg_injective he

#print axioms taper_ddd
end EHReflect.Arithmetic.Hybrid91
