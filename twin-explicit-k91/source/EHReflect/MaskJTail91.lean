import EHReflect.MaskJGrid91
import EHReflect.MaskLayer91
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
noncomputable section
namespace EHReflect.MaskFourier91
open Set MeasureTheory Filter
set_option maxHeartbeats 1000000

theorem sin_inv_bound {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    |Real.sin (c*x)/c/x|≤1/(c*x) := by
  rw [abs_div,abs_div,abs_of_pos hc,abs_of_pos hx]
  exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hc.le) hx.le).trans_eq
    (by ring)

theorem cos_tail {a b c : ℝ} (ha : 0<a) (hab : a≤b) (hc : 0<c) :
    |∫ x in a..b,Real.cos (c*x)/x|≤2/(c*a) := by
  have hb : 0<b := ha.trans_le hab
  have hu : ContinuousOn (fun x:ℝ=>1/x) (uIcc a b) := by
    apply continuous_const.continuousOn.div continuous_id.continuousOn
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (ha.trans_le hx.1).ne'
  have hv : Continuous (fun x:ℝ=>Real.sin (c*x)/c) := by fun_prop
  have hdu (x : ℝ) (hx : x∈Ioo (min a b) (max a b)) : HasDerivAt (fun x:ℝ=>1/x) (-1/x^2) x := by
    rw [min_eq_left hab,max_eq_right hab] at hx
    convert (hasDerivAt_const x (1:ℝ)).div (hasDerivAt_id x) (ha.trans hx.1).ne' using 1 <;> simp <;> ring
  have hdv (x : ℝ) (_ : x∈Ioo (min a b) (max a b)) : HasDerivAt (fun x:ℝ=>Real.sin (c*x)/c) (Real.cos (c*x)) x := by
    convert (((Real.hasDerivAt_sin (c*x)).comp x ((hasDerivAt_id x).const_mul c)).div_const c) using 1
    simp [hc.ne']
  have hu' : ContinuousOn (fun x:ℝ=> -1/x^2) (uIcc a b) := by
    apply continuous_const.continuousOn.div ((continuous_id.pow 2).continuousOn)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact pow_ne_zero 2 (ha.trans_le hx.1).ne'
  have hv' : Continuous (fun x:ℝ=>Real.cos (c*x)) := by fun_prop
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt hu hv.continuousOn hdu hdv
    (hu'.intervalIntegrable (μ:=volume)) (hv'.intervalIntegrable (μ:=volume) a b)
  have he : (∫ x in a..b,Real.cos (c*x)/x) =
      Real.sin (c*b)/c/b-Real.sin (c*a)/c/a + ∫ x in a..b,Real.sin (c*x)/(c*x^2) := by
    have hneg : (∫ x in a..b,(-1/x^2)*(Real.sin (c*x)/c)) =
        -(∫ x in a..b,Real.sin (c*x)/(c*x^2)) := by
      rw [←intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro x _
      dsimp only
      ring
    rw [hneg] at hIBP
    convert hIBP using 1 <;> try ring
    apply intervalIntegral.integral_congr
    intro x _
    ring
  have hg : ContinuousOn (fun x:ℝ=>Real.sin (c*x)/(c*x^2)) (uIcc a b) := by
    apply (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn.div
      ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (mul_pos hc (sq_pos_of_pos (ha.trans_le hx.1))).ne'
  have hDom : ContinuousOn (fun x:ℝ=>1/(c*x^2)) (uIcc a b) := by
    apply continuous_const.continuousOn.div ((continuous_const.mul (continuous_id.pow 2)).continuousOn)
    intro x hx
    rw [uIcc_of_le hab] at hx
    exact (mul_pos hc (sq_pos_of_pos (ha.trans_le hx.1))).ne'
  have hI : |∫ x in a..b,Real.sin (c*x)/(c*x^2)|≤1/c*(1/a-1/b) := by
    rw [←Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab hg.intervalIntegrable.norm hDom.intervalIntegrable (fun x hx=>?_)).trans_eq ?_
    · rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (by positivity : 0≤c*x^2)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
    · have h : (∫ x in a..b,1/(c*x^2))=(1/c)*(∫ x in a..b,1/x^2) := by
        rw [←intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp only
        rw [one_div_mul_one_div]
      rw [h,MaskRenewal91.integral_inv2 ha hab]
  rw [he]
  have habs : |Real.sin (c*b)/c/b-Real.sin (c*a)/c/a|≤|Real.sin (c*b)/c/b|+|Real.sin (c*a)/c/a| := by
    rw [sub_eq_add_neg]
    exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
  refine (abs_add_le _ _).trans ((add_le_add habs hI).trans ?_)
  refine (add_le_add_right (add_le_add (sin_inv_bound hc hb) (sin_inv_bound hc ha)) _).trans_eq ?_
  field_simp [hc.ne',ha.ne',hb.ne']
  ring

theorem J_tail_identity {T : ℝ} (hT : 10≤T) :
    J T=J 10+6*(Real.log (T/10))-8*(∫ x in (10:ℝ)..T,Real.cos x/x)+
      2*(∫ x in (10:ℝ)..T,Real.cos (2*x)/x) := by
  have h10 : 0<(10:ℝ) := by norm_num
  have ht0 : 0<T := h10.trans_le hT
  let f := fun x:ℝ=>4*(1-Real.cos x)^2/x
  have hi : IntervalIntegrable f volume 0 T := by
    simp_rw [f,j_integrand]
    exact ((a_int ht0.le).const_mul _).sub ((show IntervalIntegrable (fun x=>aKernel (2*x)) volume 0 T from by simpa using (a_int (show 0≤2*T by positivity)).comp_mul_left 2).const_mul _)
  have h1 : IntervalIntegrable f volume 0 10 :=
    hi.mono_set (by rw [uIcc_of_le h10.le,uIcc_of_le ht0.le];exact Icc_subset_Icc_right hT)
  have h2 : IntervalIntegrable f volume 10 T :=
    hi.mono_set (by rw [uIcc_of_le hT,uIcc_of_le ht0.le];exact Icc_subset_Icc_left h10.le)
  have hsum := intervalIntegral.integral_add_adjacent_intervals h1 h2
  unfold J
  change (∫ x in (0:ℝ)..T,f x)=_
  rw [←hsum]
  have he : (∫ x in (10:ℝ)..T,f x)=6*(Real.log (T/10))-8*(∫ x in (10:ℝ)..T,Real.cos x/x)+
      2*(∫ x in (10:ℝ)..T,Real.cos (2*x)/x) := by
    have hfun : f=(fun x=>6*(1/x)-8*(Real.cos x/x)+2*(Real.cos (2*x)/x)) := by
      funext x
      unfold f
      rw [Real.cos_two_mul]
      ring
    rw [hfun]
    have hC (c : ℝ) : IntervalIntegrable (fun x=>Real.cos (c*x)/x) volume 10 T :=
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn.div continuous_id.continuousOn
        (fun x hx=>by rw [uIcc_of_le hT] at hx;exact (h10.trans_le hx.1).ne')).intervalIntegrable
    have hc1 : IntervalIntegrable (fun x:ℝ=>1/x) volume 10 T :=
      (continuous_const.continuousOn.div continuous_id.continuousOn
        (fun x hx=>by rw [uIcc_of_le hT] at hx;exact (h10.trans_le hx.1).ne')).intervalIntegrable
    have hc2 : IntervalIntegrable (fun x:ℝ=>Real.cos x/x) volume 10 T := by simpa using hC 1
    rw [intervalIntegral.integral_add ((hc1.const_mul _).sub (hc2.const_mul _)) ((hC 2).const_mul _),
      intervalIntegral.integral_sub (hc1.const_mul _) (hc2.const_mul _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
      integral_one_div_of_pos h10 ht0]
  rw [he]
  change _ = _
  unfold f
  ring

theorem J_bound {T : ℝ} (hT : 0≤T) :
    J T≤3*Real.log (1+T^2)+5 := by
  by_cases h : T≤10
  · exact J_small hT h
  have ht : 0<T := lt_trans (by norm_num) (lt_of_not_ge h)
  rw [J_tail_identity (le_of_not_ge h)]
  have hC1:=abs_le.mp (cos_tail (a:=10) (b:=T) (c:=1) (by norm_num) (le_of_not_ge h) (by norm_num))
  have hC2:=abs_le.mp (cos_tail (a:=10) (b:=T) (c:=2) (by norm_num) (le_of_not_ge h) (by norm_num))
  simp only [one_mul] at hC1
  norm_num at hC1 hC2
  have hlog := log_lower_piece (n:=3) (z:=10/8) (by norm_num)
  norm_num at hlog
  have hnum : ((jPolyQ 10-6*(69/100*3+1-1/(10/8:ℚ))+18/10:ℚ):ℝ)≤5 := by exact_mod_cast tail_poly
  push_cast at hnum
  rw [cast_jPoly] at hnum
  norm_num at hnum
  have hJ:=J_upper_poly (T:=10) (by norm_num) le_rfl
  norm_num at hJ
  have hlogT := Real.log_div ht.ne' (by norm_num : (10:ℝ)≠0)
  rw [hlogT]
  have hlogT' := Real.log_le_log (sq_pos_of_pos ht) (by linarith : T^2≤1+T^2)
  rw [Real.log_pow] at hlogT'
  norm_num at hlogT'
  linarith [hC1.1,hC2.2]
#print axioms J_bound
end EHReflect.MaskFourier91
