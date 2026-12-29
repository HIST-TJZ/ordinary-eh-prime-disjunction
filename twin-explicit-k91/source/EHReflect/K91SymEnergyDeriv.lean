import EHReflect.K91SmoothedProfiles
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

def symEPrime91 (t : ℝ) :=
  -cumulative91 symHi91 symCoeff191 t -
  2*cumulative91 symHi91 symCoeff291 t*(1/2-t) -
  4*cumulative91 symHi91 symCoeff491 t*(1/2-t)^3

def symEDouble91 (t : ℝ) :=
  2*cumulative91 symHi91 symCoeff291 t +
  12*cumulative91 symHi91 symCoeff491 t*(1/2-t)^2

theorem symCoeff_balance91 (t : ℝ) (ht : t<1/2) :
    symCoeff091 t+symCoeff191 t*(1/2-t)+symCoeff291 t*(1/2-t)^2+symCoeff491 t*(1/2-t)^4=0 := by
  unfold symCoeff091 symCoeff191 symCoeff291 symCoeff491
  set x : ℝ := 1/2-t
  have hx : x≠0 := sub_ne_zero.mpr ht.ne'
  field_simp [hx] <;> ring

theorem symCoeff_balancePrime91 (t : ℝ) (ht : t<1/2) :
    symCoeff191 t+2*symCoeff291 t*(1/2-t)+4*symCoeff491 t*(1/2-t)^3=0 := by
  unfold symCoeff191 symCoeff291 symCoeff491
  set x : ℝ := 1/2-t
  have hx : x≠0 := sub_ne_zero.mpr ht.ne'
  field_simp [hx] <;> ring

theorem symE_hasDeriv91 (t : ℝ) (ht : t<1/2) :
    HasDerivAt symE91 (symEPrime91 t) t := by
  have h0 := cumulative_deriv91 symCoeff_smooth91.1.continuous symHi91 t
  have h1 := cumulative_deriv91 symCoeff_smooth91.2.1.continuous symHi91 t
  have h2 := cumulative_deriv91 symCoeff_smooth91.2.2.1.continuous symHi91 t
  have h4 := cumulative_deriv91 symCoeff_smooth91.2.2.2.continuous symHi91 t
  have hx : HasDerivAt (fun x:ℝ=>1/2-x) (-1) t := by
    simpa using (hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)
  have H := (((h0.add (h1.mul hx)).add (h2.mul (hx.pow 2))).add (h4.mul (hx.pow 4)))
  convert H using 1
  unfold symEPrime91
  linear_combination symCoeff_balance91 t ht

theorem symEPrime_hasDeriv91 (t : ℝ) (ht : t<1/2) :
    HasDerivAt symEPrime91 (symEDouble91 t) t := by
  have h1 := cumulative_deriv91 symCoeff_smooth91.2.1.continuous symHi91 t
  have h2 := cumulative_deriv91 symCoeff_smooth91.2.2.1.continuous symHi91 t
  have h4 := cumulative_deriv91 symCoeff_smooth91.2.2.2.continuous symHi91 t
  have hx : HasDerivAt (fun x:ℝ=>1/2-x) (-1) t := by
    simpa using (hasDerivAt_const t (1/2:ℝ)).sub (hasDerivAt_id t)
  have H := ((h1.neg.sub ((h2.const_mul 2).mul hx)).sub ((h4.const_mul 4).mul (hx.pow 3)))
  convert H using 1
  unfold symEDouble91
  linear_combination -(symCoeff_balancePrime91 t ht)

theorem symE_deriv_eq91 {t : ℝ} (ht : t<1/2) : deriv symE91 t=symEPrime91 t :=
  (symE_hasDeriv91 t ht).deriv

theorem symE_deriv2_eq91 {t : ℝ} (ht : t<1/2) : deriv (deriv symE91) t=symEDouble91 t := by
  have h := (symEPrime_hasDeriv91 t ht).congr_of_eventuallyEq (show deriv symE91=ᶠ[𝓝 t] symEPrime91 from by
    filter_upwards [gt_mem_nhds ht] with x hx
    exact symE_deriv_eq91 hx)
  exact h.deriv

theorem symE_deriv_zero91 {t : ℝ} (ht : symHi91<t) : deriv symE91 t=0 := by
  have H := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (show symE91=ᶠ[𝓝 t] (fun _=>0) from by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact symE_zero91 hx.le)
  simpa using H.deriv

theorem symE_deriv2_zero91 {t : ℝ} (ht : symHi91<t) : deriv (deriv symE91) t=0 := by
  have H := (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq (show deriv symE91=ᶠ[𝓝 t] (fun _=>0) from by
    filter_upwards [lt_mem_nhds ht] with x hx
    exact symE_deriv_zero91 hx)
  simpa using H.deriv

#print axioms symE_deriv_eq91
#print axioms symE_deriv2_eq91
end EHReflect
