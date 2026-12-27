import EHReflect.SmoothEnergy91
noncomputable section
namespace EHReflect.Arithmetic.Quartic91
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff Interval
open DirectMark224

def physical (e h x : ℝ) := smooth e (x/h)

theorem physical_smooth (e h : ℝ) : ContDiff ℝ ∞ (physical e h) :=
  (smooth_smooth e).comp (contDiff_id.div_const _)

theorem physical_deriv (e h x : ℝ) : deriv (physical e h) x=deriv (smooth e) (x/h)/h := by
  have hC := smooth_smooth e
  have hh := (hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)
  convert hh.deriv using 1 <;> simp [physical,Function.comp_def,div_eq_mul_inv]

theorem physical_dd (e h x : ℝ) : deriv (deriv (physical e h)) x=deriv (deriv (smooth e)) (x/h)/h^2 := by
  rw [show deriv (physical e h)=fun x=>deriv (smooth e) (x/h)/h from funext (physical_deriv e h)]
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2
  have hh := ((hC.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const h)).div_const h
  convert hh.deriv using 1 <;> simp [Function.comp_def,div_eq_mul_inv] <;> ring

theorem physical_support {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) :
    ∀ x,L*h≤x → physical e h x=0 := fun x hx=>smooth_right he he' ((le_div_iff₀ hh).mpr hx)

theorem smooth_d_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (smooth e) x=0 := deriv_const_right hx (fun t ht=>smooth_right he he' ht.le)

theorem smooth_dd_zero {e x : ℝ} (he : 0<e) (he' : e≤ell) (hx : L<x) :
    deriv (deriv (smooth e)) x=0 := deriv_const_right hx (fun t ht=>smooth_d_zero he he' ht)

theorem zero_tail {F : ℝ→ℝ} (h : ∀ x,L<x → F x=0) {z : ℝ} (hz : L≤z) :
    (∫ x in L..z,(F x)^2)=0 := by
  rw [intervalIntegral.integral_of_le hz]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro x hx
  rw [h _ hx.1];simp

theorem physical_energy1 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    energy497 (physical e h)=(∫ x in (0:ℝ)..L,(deriv (smooth e) x)^2)/h := by
  unfold energy497
  simp_rw [physical_deriv,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (smooth e) (x/h))^2)*(h^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (smooth e) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_d_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_energy2 {e h : ℝ} (he : 0<e) (he' : e≤ell) (hh : 0<h) (hr : L*h≤1) :
    cumulative (deriv (deriv (physical e h))) 1=(∫ x in (0:ℝ)..L,(deriv (deriv (smooth e)) x)^2)/h^3 := by
  unfold cumulative
  simp_rw [physical_dd,div_pow,div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const]
  change (∫ x in (0:ℝ)..1,(deriv (deriv (smooth e)) (x/h))^2)*((h^2)^2)⁻¹=_
  rw [intervalIntegral.integral_comp_div (f:=fun x=>(deriv (deriv (smooth e)) x)^2) hh.ne']
  simp only [zero_div,one_div,smul_eq_mul]
  have hz := (le_div_iff₀ hh).mpr hr
  have hC := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp (smooth_smooth e)).2).2.continuous.pow 2
  have hA := intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable (μ:=volume) 0 L) (hC.intervalIntegrable (μ:=volume) L (1/h))
  rw [zero_tail (fun _ hx=>smooth_dd_zero he he' hx) hz,add_zero] at hA
  rw [one_div] at hA
  rw [← hA]
  field_simp [hh.ne'];ring

theorem physical_exists {h : ℝ} (hh : 0<h) (hr : L*h≤1) :
    ∃ e B,0<e ∧ e≤ell ∧ WidePower224.Clip L (clip e) ∧
      ContDiff ℝ ∞ (physical e h) ∧ SmoothCost 8 B (physical e h) ∧ Ends (physical e h) ∧
      (∀ x,L*h<x → physical e h x=0) ∧
      energy497 (physical e h)≤246/h ∧ cumulative (deriv (deriv (physical e h))) 1≤97300000/h^3 := by
  obtain ⟨e,he,he',hE1,hE2⟩ := smooth_energy_exists
  have hc := physical_smooth e h
  have hs := physical_support he he' hh
  have hends : Ends (physical e h) := fun x hx=>hs _ (hr.trans hx)
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=1) hc (fun x hx=>hends _ hx.le) 8
  refine ⟨e,B,he,he',clip_info he he',hc,hB,hends,fun x hx=>hs _ hx.le,?_,?_⟩
  · rw [physical_energy1 he he' hh hr];exact div_le_div_of_nonneg_right hE1.le hh.le
  · rw [physical_energy2 he he' hh hr];exact div_le_div_of_nonneg_right hE2.le (by positivity)

#print axioms physical_exists
end EHReflect.Arithmetic.Quartic91
