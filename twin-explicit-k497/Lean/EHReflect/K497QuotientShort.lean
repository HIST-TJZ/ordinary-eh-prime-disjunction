import EHReflect.K497QuotientEnergy
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
theorem quotient_energy_short {F G H : ℝ→ℝ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (H x) x) (hH : Continuous H)
    {t w : ℝ} (ht : 0<t) (hw : 0≤w) (hwt : w+t≤1) :
    (∫ x in (0:ℝ)..w,(deriv (quotientStep F t) x)^2) ≤ ∫ x in (0:ℝ)..1,(H x)^2 := by
  let g := fun x s : ℝ => (H (x+s))^2
  have hcont : Continuous (Function.uncurry g) := (hH.comp (continuous_fst.add continuous_snd)).pow 2
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=w)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=t))).exists_bound_of_continuousOn hcont.continuousOn
  have hrect : Integrable (Function.uncurry g) ((boxMeasure w).prod (boxMeasure t)) :=
    rect_int hcont.measurable fun x hx s hs => by simpa [Real.norm_eq_abs] using hC (x,s) ⟨hx,hs⟩
  have hi : IntervalIntegrable (fun x=>∫ s in (0:ℝ)..t,g x s) volume 0 w := by
    unfold boxMeasure at hrect
    simp_rw [← int_Icc ht.le]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hw]
    exact hrect.integral_prod_left
  have hj : IntervalIntegrable (fun s=>∫ x in (0:ℝ)..w,g x s) volume 0 t := by
    unfold boxMeasure at hrect
    simp_rw [← int_Icc hw]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht.le]
    exact hrect.integral_prod_right
  have hd (x : ℝ) : HasDerivAt (quotientStep F t) (quotientStep G t x) x := (stepDiff_deriv hF t x).div_const t
  have hg : Continuous (quotientStep G t) := (stepDiff_continuous (continuous_iff_continuousAt.mpr fun x=>(hG x).continuousAt) t).div_const t
  have hpoint (x : ℝ) : (deriv (quotientStep F t) x)^2≤(∫ s in (0:ℝ)..t,g x s)/t := by
    rw [(hd x).deriv]
    have he : quotientStep G t x = -((∫ s in (0:ℝ)..t,H (x+s))/t) := by
      rw [quotientStep,stepDiff]
      have hder (s : ℝ) : HasDerivAt (fun u=>G (x+u)) (H (x+s)) s := by
        simpa only [mul_one] using (hG (x+s)).comp s ((hasDerivAt_id' s).const_add x)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _=>hder s) ((hH.comp (continuous_const.add continuous_id)).intervalIntegrable _ _),add_zero]
      ring
    rw [he,neg_sq]
    exact mean_square (hH.comp (continuous_const.add continuous_id)) ht
  have hdercont : Continuous (fun x=>deriv (quotientStep F t) x) := by
    convert hg using 1
    ext x; exact (hd x).deriv
  apply le_trans (intervalIntegral.integral_mono_on hw ((hdercont.pow 2).intervalIntegrable 0 w) (hi.div_const t) fun x _=>hpoint x)
  rw [intervalIntegral.integral_div,rect_swap hw ht.le hrect]
  apply (div_le_iff₀ ht).2
  have hinner (s : ℝ) (hs : s∈Icc (0:ℝ) t) : (∫ x in (0:ℝ)..w,g x s)≤∫ x in (0:ℝ)..1,(H x)^2 := by
    have he : (∫ x in (0:ℝ)..w,g x s) = ∫ x in s..(w+s),(H x)^2 := by
      unfold g
      simpa only [zero_add] using (intervalIntegral.integral_comp_add_right (f:=fun x:ℝ=>(H x)^2) (a:=0) (b:=w) s)
    rw [he]
    exact intervalIntegral.integral_mono_interval hs.1 (by linarith only [hw]) (by linarith only [hs.2,hwt])
      (Eventually.of_forall fun _=>sq_nonneg _) ((hH.pow 2).intervalIntegrable 0 1)
  have hbound := intervalIntegral.integral_mono_on ht.le hj (continuous_const.intervalIntegrable 0 t) hinner
  simpa [intervalIntegral.integral_const,mul_comm] using hbound

#print axioms quotient_energy_short
end EHReflect.Resolution.K497Integration.Rate
