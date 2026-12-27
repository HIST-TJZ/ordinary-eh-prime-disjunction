import EHReflect.K497RatePowers
import EHReflect.CrossRect
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four

theorem mean_square {g : ℝ→ℝ} (hg : Continuous g) {t : ℝ} (ht : 0<t) :
    ((∫ s in (0:ℝ)..t, g s)/t)^2 ≤ (∫ s in (0:ℝ)..t, (g s)^2)/t := by
  let m := (∫ s in (0:ℝ)..t, g s)/t
  have hi := hg.intervalIntegrable (μ:=volume) 0 t
  have hi2 := (hg.pow 2).intervalIntegrable (μ:=volume) 0 t
  have hc := (continuous_const : Continuous (fun _ : ℝ=>m^2)).intervalIntegrable (μ:=volume) 0 t
  have h₀ : 0≤∫ s in (0:ℝ)..t, (g s-m)^2 := intervalIntegral.integral_nonneg ht.le fun _ _=>sq_nonneg _
  have he : (∫ s in (0:ℝ)..t,(g s-m)^2) = (∫ s in (0:ℝ)..t,(g s)^2) - 2*m*(∫ s in (0:ℝ)..t,g s)+t*m^2 := by
    calc
      _ = ∫ s in (0:ℝ)..t,((g s)^2-2*m*g s)+m^2 := intervalIntegral.integral_congr fun _ _=>by ring
      _ = _ := by
        rw [intervalIntegral.integral_add (hi2.sub (hi.const_mul _)) hc,
          intervalIntegral.integral_sub hi2 (hi.const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const]
        simp
  rw [he] at h₀
  have hm : t*m = ∫ s in (0:ℝ)..t,g s := by dsimp [m]; field_simp
  change m^2≤_ 
  apply (le_div_iff₀ ht).2
  nlinarith only [h₀,congrArg (fun x:ℝ=>2*m*x) hm]

-- Generic energy estimate for divided differences of a compact smooth profile.
theorem quotient_energy {F G H : ℝ→ℝ} (hF : ∀ x, HasDerivAt F (G x) x)
    (hG : ∀ x, HasDerivAt G (H x) x) (hH : Continuous H)
    (hz : ∀ x, 1≤x→H x=0) {t : ℝ} (ht : 0<t) :
    energy497 (quotientStep F t) ≤ ∫ x in (0:ℝ)..1,(H x)^2 := by
  let g := fun x s : ℝ => (H (x+s))^2
  have hcont : Continuous (Function.uncurry g) := (hH.comp (continuous_fst.add continuous_snd)).pow 2
  obtain ⟨C,hC⟩ := ((isCompact_Icc (a:=(0:ℝ)) (b:=1)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=t))).exists_bound_of_continuousOn hcont.continuousOn
  have hrect : Integrable (Function.uncurry g) ((boxMeasure 1).prod (boxMeasure t)) :=
    rect_int hcont.measurable fun x hx s hs => by simpa [Real.norm_eq_abs] using hC (x,s) ⟨hx,hs⟩
  have hi : IntervalIntegrable (fun x=>∫ s in (0:ℝ)..t,g x s) volume 0 1 := by
    unfold boxMeasure at hrect
    simp_rw [← int_Icc ht.le]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ)≤1)]
    exact hrect.integral_prod_left
  have hj : IntervalIntegrable (fun s=>∫ x in (0:ℝ)..1,g x s) volume 0 t := by
    unfold boxMeasure at hrect
    simp_rw [← int_Icc (by norm_num : (0:ℝ)≤1)]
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
  unfold energy497
  have hdercont : Continuous (fun x=>deriv (quotientStep F t) x) := by
    convert hg using 1
    ext x; exact (hd x).deriv
  apply le_trans (intervalIntegral.integral_mono_on (by norm_num) ((hdercont.pow 2).intervalIntegrable 0 1) (hi.div_const t) fun x _=>hpoint x)
  rw [intervalIntegral.integral_div,rect_swap (by norm_num : (0:ℝ)≤1) ht.le hrect]
  apply (div_le_iff₀ ht).2
  have hinner (s : ℝ) (hs : s∈Icc (0:ℝ) t) : (∫ x in (0:ℝ)..1,g x s)≤∫ x in (0:ℝ)..1,(H x)^2 := by
    have he : (∫ x in (0:ℝ)..1,g x s) = ∫ x in s..(1+s),(H x)^2 := by
      unfold g
      simpa only [zero_add] using (intervalIntegral.integral_comp_add_right (f:=fun x:ℝ=>(H x)^2) (a:=0) (b:=1) s)
    rw [he]
    have hin (a b : ℝ) := (hH.pow 2).intervalIntegrable (μ:=volume) a b
    have htail : (∫ x in (1:ℝ)..(1+s),(H x)^2)=0 := by
      calc
        _ = ∫ _x in (1:ℝ)..(1+s),(0:ℝ) := by
          apply intervalIntegral.integral_congr
          intro x hx
          rw [uIcc_of_le (by linarith only [hs.1] : (1:ℝ)≤1+s)] at hx
          simp [hz x hx.1]
        _ = 0 := by simp
    have h0 : 0≤∫ x in (0:ℝ)..s,(H x)^2 := intervalIntegral.integral_nonneg hs.1 fun _ _=>sq_nonneg _
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hin 0 s) (hin s (1+s))
    have hsum' := intervalIntegral.integral_add_adjacent_intervals (hin 0 1) (hin 1 (1+s))
    linarith only [hsum,hsum',htail,h0]
  have hbound := intervalIntegral.integral_mono_on ht.le hj (continuous_const.intervalIntegrable 0 t) hinner
  simpa [intervalIntegral.integral_const,mul_comm] using hbound

#print axioms mean_square
#print axioms quotient_energy
end EHReflect.Resolution.K497Integration.Rate
