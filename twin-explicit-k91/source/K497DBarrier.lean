import K497Contract
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology intervalIntegral

def dbarrier (C D h x : ℝ) : ℝ :=
  if x ≤ h then 2*C*x else C*h + 2*D + 2*D*(Real.log x-Real.log h)

theorem dbarrier_low {C D h x : ℝ} (hx : x ≤ h) :
    dbarrier C D h x = 2*C*x := if_pos hx

theorem dbarrier_high {C D h x : ℝ} (hx : h < x) :
    dbarrier C D h x = C*h + 2*D + 2*D*(Real.log x-Real.log h) := if_neg (not_le.mpr hx)

theorem dbarrier_nn {C D h x : ℝ} (hC : 0≤C) (hD : 0≤D) (hh : 0<h) (hx : 0≤x) :
    0≤dbarrier C D h x := by
  by_cases ht : x≤h
  · rw [dbarrier_low ht]; positivity
  · rw [dbarrier_high (lt_of_not_ge ht)]
    have hn : 0 ≤ Real.log x-Real.log h := sub_nonneg.mpr (Real.log_le_log hh (le_of_not_ge ht))
    positivity

theorem dbarrier_meas (C D h : ℝ) : Measurable (dbarrier C D h) := by
  unfold dbarrier
  exact (measurable_const.mul measurable_id).ite (measurableSet_le measurable_id measurable_const)
    (measurable_const.add (measurable_const.mul (Real.measurable_log.sub measurable_const)))

theorem dbarrier_bound {C D h x y : ℝ} (hC : 0≤C) (hD : 0≤D) (hh : 0<h)
    (hx : 0≤x) (hxy : x≤y) (hyh : h≤y) :
    dbarrier C D h x ≤ max (2*C*h) (C*h+2*D+2*D*(Real.log y-Real.log h)) := by
  by_cases ht : x≤h
  · rw [dbarrier_low ht]
    exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans (le_max_left _ _)
  · rw [dbarrier_high (lt_of_not_ge ht)]
    have he := Real.log_le_log (hh.trans (lt_of_not_ge ht)) hxy
    exact (show C*h+2*D+2*D*(Real.log x-Real.log h)≤C*h+2*D+2*D*(Real.log y-Real.log h) by
      linarith only [mul_nonneg hD (sub_nonneg.mpr he)]).trans (le_max_right _ _)

theorem dbarrier_integrable {C D h x y : ℝ} (hC : 0≤C) (hD : 0≤D) (hh : 0<h)
    (hx : 0≤x) (hyh : h≤y) :
    IntervalIntegrable (fun u : ℝ => dbarrier C D h (min u x)) volume 0 y := by
  refine interval_bd (C:=max (2*C*h) (C*h+2*D+2*D*(Real.log y-Real.log h))) ((dbarrier_meas C D h).comp (measurable_id.min measurable_const)) ?_ (hh.le.trans hyh)
  intro u hu
  have hm := le_min hu.1 hx
  rw [abs_of_nonneg (dbarrier_nn hC hD hh hm)]
  exact dbarrier_bound hC hD hh hm ((min_le_left _ _).trans hu.2) hyh

theorem dbarrier_int {C D h x : ℝ} (hC : 0≤C) (hD : 0≤D) (hh : 0<h) (hx : h<x) :
    (∫ u in (0:ℝ)..x, dbarrier C D h u) =
      C*h^2 + (C*h+2*D)*(x-h)+2*D*(x*Real.log x-x*Real.log h-x+h) := by
  have hi : IntervalIntegrable (dbarrier C D h) volume 0 x := by
    refine interval_bd (C:=max (2*C*h) (C*h+2*D+2*D*(Real.log x-Real.log h))) (dbarrier_meas _ _ _) ?_ (hh.le.trans hx.le)
    intro u hu
    rw [abs_of_nonneg (dbarrier_nn hC hD hh hu.1)]
    exact dbarrier_bound hC hD hh hu.1 hu.2 hx.le
  have h₁ := hi.mono_set (c:=0) (d:=h) (by rw [uIcc_of_le hh.le,uIcc_of_le (hh.le.trans hx.le)];exact Icc_subset_Icc le_rfl hx.le)
  have h₂ := hi.mono_set (c:=h) (d:=x) (by rw [uIcc_of_le hx.le,uIcc_of_le (hh.le.trans hx.le)];exact Icc_subset_Icc hh.le le_rfl)
  rw [← integral_add_adjacent_intervals h₁ h₂]
  have hlow : (∫ u in (0:ℝ)..h,dbarrier C D h u)=C*h^2 := by
    calc
      _ = ∫ u in (0:ℝ)..h,2*C*u := integral_congr fun u hu => dbarrier_low
        ((by rwa [uIcc_of_le hh.le] at hu : u∈Icc 0 h).2)
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_id];ring
  have hhigh : (∫ u in h..x,dbarrier C D h u) =
      ∫ u in h..x,C*h+2*D+2*D*(Real.log u-Real.log h) := by
    apply intervalIntegral.integral_congr_ae_restrict
    rw [uIoc_of_le hx.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact dbarrier_high hu.1
  rw [hlow,hhigh,intervalIntegral.integral_add intervalIntegrable_const
    (((intervalIntegrable_log' (a:=h) (b:=x)).sub intervalIntegrable_const).const_mul _)]
  simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub intervalIntegrable_log' intervalIntegrable_const,
    integral_log,intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem dbarrier_min_deficit {C D h x y : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hh : 0<h) (hx : h<x) (hy : x≤y) :
    2*D*x + (∫ u in (0:ℝ)..y,dbarrier C D h (min u x)) = y*dbarrier C D h x := by
  have hi := dbarrier_integrable hC hD hh (hh.le.trans hx.le) (hx.le.trans hy)
  have h₁ := hi.mono_set (c:=0) (d:=x) (by
    rw [uIcc_of_le (hh.le.trans hx.le),uIcc_of_le (hh.le.trans (hx.le.trans hy))];exact Icc_subset_Icc le_rfl hy)
  have h₂ := hi.mono_set (c:=x) (d:=y) (by
    rw [uIcc_of_le hy,uIcc_of_le (hh.le.trans (hx.le.trans hy))];exact Icc_subset_Icc (hh.le.trans hx.le) le_rfl)
  rw [← integral_add_adjacent_intervals h₁ h₂]
  have hs₁ : (∫ u in (0:ℝ)..x,dbarrier C D h (min u x)) = ∫ u in (0:ℝ)..x,dbarrier C D h u := by
    apply integral_congr
    intro u hu
    change dbarrier C D h (min u x)=dbarrier C D h u
    rw [min_eq_left ((by rwa [uIcc_of_le (hh.le.trans hx.le)] at hu : u∈Icc 0 x).2)]
  have hs₂ : (∫ u in x..y,dbarrier C D h (min u x))=∫ _ in x..y,dbarrier C D h x := by
    apply integral_congr
    intro u hu
    change dbarrier C D h (min u x)=dbarrier C D h x
    rw [min_eq_right ((by rwa [uIcc_of_le hy] at hu : u∈Icc x y).1)]
  rw [hs₁,hs₂,dbarrier_int hC hD hh hx,intervalIntegral.integral_const,smul_eq_mul,dbarrier_high hx]
  ring
#print axioms dbarrier_min_deficit
end EHReflect.Moments.K497
