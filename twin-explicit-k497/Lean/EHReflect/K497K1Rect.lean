import EHReflect.K497K1Triangle
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

theorem reciprocal_secant {a b u : ℝ} (ha : 0<a) (hab : a<b) (hu : u∈Icc a b) :
    1/u≤ ((b-u)/a+(u-a)/b)/(b-a) := by
  have hup : 0<u := ha.trans_le hu.1
  have hb : 0<b := ha.trans hab
  apply (le_div_iff₀ (sub_pos.mpr hab)).2
  rw [div_mul_eq_mul_div]
  -- Multiply by the positive common denominator a*b*u.
  have hden : 0<a*b*u := by positivity
  apply le_of_mul_le_mul_right _ hden
  have hh : (b-a)*a*b ≤ ((b-u)*b+(u-a)*a)*u := by
    have hn : 0≤(b-a)*(u-a)*(b-u) := mul_nonneg (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hu.1)) (sub_nonneg.mpr hu.2)
    nlinarith only [hn]
  convert hh using 1 <;> field_simp [ha.ne',hb.ne',hup.ne'] <;> ring

-- Exact trapezoid bound for reciprocal on an interval separated from its pole.
theorem reciprocal_trapezoid {a b : ℝ} (ha : 0<a) (hab : a<b) :
    (∫ u in a..b,1/u)≤(b-a)/2*(1/a+1/b) := by
  have hb : 0<b := ha.trans hab
  have hG : Continuous (fun u:ℝ=>((b-u)/a+(u-a)/b)/(b-a)) := by fun_prop
  have hF : IntervalIntegrable (fun u:ℝ=>1/u) volume a b :=
    (continuous_const.continuousOn.div continuous_id.continuousOn (fun x hx => by
      rw [uIcc_of_le hab.le] at hx; exact (ha.trans_le hx.1).ne')).intervalIntegrable
  have h := intervalIntegral.integral_mono_on hab.le hF (hG.intervalIntegrable a b) fun u hu=>reciprocal_secant ha hab hu
  have he : (∫ u in a..b,((b-u)/a+(u-a)/b)/(b-a)) = (b-a)/2*(1/a+1/b) := by
    have hc1 : Continuous (fun u:ℝ=>(b-u)/a) := by fun_prop
    have hc2 : Continuous (fun u:ℝ=>(u-a)/b) := by fun_prop
    have hc3 : Continuous (fun _ : ℝ=>b) := continuous_const
    have hc4 : Continuous (fun _ : ℝ=>a) := continuous_const
    have hc5 : Continuous (fun u:ℝ=>u) := continuous_id
    rw [intervalIntegral.integral_div,intervalIntegral.integral_add (hc1.intervalIntegrable a b) (hc2.intervalIntegrable a b),intervalIntegral.integral_div,intervalIntegral.integral_div,
      intervalIntegral.integral_sub (hc3.intervalIntegrable a b) (hc5.intervalIntegrable a b),intervalIntegral.integral_sub (hc5.intervalIntegrable a b) (hc4.intervalIntegrable a b),intervalIntegral.integral_const,intervalIntegral.integral_const,integral_id]
    simp only [smul_eq_mul]
    field_simp [ha.ne',hb.ne',(sub_ne_zero.mpr hab.ne.symm)]
    ring
  rwa [he] at h


theorem reciprocal_right {x c d : ℝ} (hxc : x<c) (hcd : c<d) :
    (∫ y in c..d,1/(y-x))≤(d-c)/2*(1/(c-x)+1/(d-x)) := by
  have he := intervalIntegral.integral_comp_add_right (f:=fun y:ℝ=>1/y) (a:=c) (b:=d) (-x)
  simp only [← sub_eq_add_neg] at he
  rw [he]
  have ht := reciprocal_trapezoid (sub_pos.mpr hxc) (by linarith : c-x<d-x)
  convert ht using 1 <;> ring

theorem reciprocal_left {a b y : ℝ} (hab : a<b) (hby : b<y) :
    (∫ x in a..b,1/(y-x))≤(b-a)/2*(1/(y-a)+1/(y-b)) := by
  have he := intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ=>1/x) (a:=a) (b:=b) y
  rw [he]
  have ht := reciprocal_trapezoid (sub_pos.mpr hby) (by linarith : y-b<y-a)
  convert ht using 1 <;> ring

theorem separated_rect {g : ℝ→ℝ} (hg : Continuous g) {a b c d C : ℝ}
    (hab : a<b) (hbc : b<c) (hcd : c<d) (hC : 0≤C)
    (hbound : ∀ x∈Icc a b,∀ y∈Icc c d,|g x-g y|≤C)
    (hint : IntervalIntegrable (fun x=>∫ y in c..d,(g x-g y)^2/(y-x)) volume a b) :
    (∫ x in a..b,∫ y in c..d,(g x-g y)^2/(y-x))≤
      C^2*(b-a)*(d-c)/4*(1/(c-a)+1/(c-b)+1/(d-a)+1/(d-b)) := by
  let H := fun x=> C^2*((d-c)/2)*(1/(c-x)+1/(d-x))
  have hcx : ContinuousOn (fun x:ℝ=>1/(c-x)) (uIcc a b) :=
    continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn (fun x hx=>by
      rw [uIcc_of_le hab.le] at hx; exact sub_ne_zero.mpr (ne_of_gt (hx.2.trans_lt hbc)))
  have hdx : ContinuousOn (fun x:ℝ=>1/(d-x)) (uIcc a b) :=
    continuous_const.continuousOn.div (continuous_const.sub continuous_id).continuousOn (fun x hx=>by
      rw [uIcc_of_le hab.le] at hx; exact sub_ne_zero.mpr (ne_of_gt (hx.2.trans_lt (hbc.trans hcd))))
  have HH : IntervalIntegrable H volume a b := (continuous_const.continuousOn.mul (hcx.add hdx)).intervalIntegrable
  have hp (x : ℝ) (hx : x∈Icc a b) : (∫ y in c..d,(g x-g y)^2/(y-x))≤H x := by
    have hden : ∀ y∈uIcc c d, y-x≠0 := fun y hy=>by
      rw [uIcc_of_le hcd.le] at hy; exact sub_ne_zero.mpr (ne_of_gt ((hx.2.trans_lt hbc).trans_le hy.1))
    have hf : IntervalIntegrable (fun y:ℝ=>(g x-g y)^2/(y-x)) volume c d :=
      (((continuous_const.sub hg).pow 2).continuousOn.div (continuous_id.sub continuous_const).continuousOn hden).intervalIntegrable
    have hrec : IntervalIntegrable (fun y:ℝ=>1/(y-x)) volume c d :=
      (continuous_const.continuousOn.div (continuous_id.sub continuous_const).continuousOn hden).intervalIntegrable
    have hm := intervalIntegral.integral_mono_on hcd.le hf (hrec.const_mul (C^2)) (fun y hy => by
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hbound x hx y hy) 2
      rw [sq_abs] at hsq
      have hpos := sub_nonneg.mpr ((hx.2.trans hbc.le).trans hy.1)
      convert mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hpos) using 1 <;> ring)
    rw [intervalIntegral.integral_const_mul] at hm
    refine hm.trans ?_
    unfold H
    exact (mul_le_mul_of_nonneg_left (reciprocal_right (hx.2.trans_lt hbc) hcd) (sq_nonneg C)).trans_eq (by ring)
  have h := intervalIntegral.integral_mono_on hab.le hint HH hp
  apply h.trans
  unfold H
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add hcx.intervalIntegrable hdx.intervalIntegrable]
  have h1 := reciprocal_left hab hbc
  have h2 := reciprocal_left hab (hbc.trans hcd)
  have hp0 : 0≤C^2*((d-c)/2) := mul_nonneg (sq_nonneg _) (div_nonneg (sub_nonneg.mpr hcd.le) (by norm_num))
  exact (mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp0).trans_eq (by ring)

#print axioms reciprocal_secant
#print axioms reciprocal_trapezoid
#print axioms separated_rect
end EHReflect.Resolution.K497
