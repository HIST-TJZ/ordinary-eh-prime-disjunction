import EHReflect.K497K1Rect
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option linter.unusedVariables false
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius

theorem inv_sqrt_rpow {x : ℝ} (hx : 0≤x) : (Real.sqrt x)⁻¹=x^(-(1/2:ℝ)) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_neg hx]

theorem inv_sqrt_integrable {w : ℝ} (hw : 0≤w) : IntervalIntegrable (fun x:ℝ=>(Real.sqrt x)⁻¹) volume 0 w := by
  have hh := intervalIntegral.intervalIntegrable_rpow' (r:=-(1/2:ℝ)) (a:=0) (b:=w) (by norm_num)
  apply hh.congr
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  have hx' := (uIoc_of_le hw) ▸ hx
  exact (inv_sqrt_rpow hx'.1.le).symm

theorem inv_sqrt_integral {w : ℝ} (hw : 0≤w) : (∫ x in (0:ℝ)..w,(Real.sqrt x)⁻¹)=2*Real.sqrt w := by
  have he := integral_rpow (a:=0) (b:=w) (r:=-(1/2:ℝ)) (Or.inl (by norm_num))
  have heq : (∫ x in (0:ℝ)..w,(Real.sqrt x)⁻¹)=∫ x in (0:ℝ)..w,x^(-(1/2:ℝ)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hw] at hx
    exact inv_sqrt_rpow hx.1
  rw [heq]
  rw [show -(1/2:ℝ)+1=1/2 by norm_num,Real.zero_rpow (by norm_num : (1/2:ℝ)≠0),sub_zero,← Real.sqrt_eq_rpow] at he
  linarith

theorem adjacent_rect {g : ℝ→ℝ} (hg : Continuous g) {a b c C : ℝ}
    (hab : a<b) (hbc : b<c) (hC : 0≤C)
    (hbound : ∀ x∈Icc a b,∀ y∈Icc b c,|g x-g y|≤C)
    (hi : IntervalIntegrable (fun x=>∫ y in b..c,(g x-g y)^2/(y-x)) volume a b) :
    (∫ x in a..b,∫ y in b..c,(g x-g y)^2/(y-x))≤C^2*((b-a)+(c-b)) := by
  let H := fun x=> C^2*Real.sqrt (c-b)*(Real.sqrt (b-x))⁻¹
  have hcompL : IntervalIntegrable (fun x:ℝ=>(Real.sqrt (b-x))⁻¹) volume a b := by
    simpa only [sub_zero,sub_sub_cancel] using ((inv_sqrt_integrable (sub_nonneg.mpr hab.le)).comp_sub_left b).symm
  have hcompR : IntervalIntegrable (fun y:ℝ=>(Real.sqrt (y-b))⁻¹) volume b c := by
    simpa only [sub_eq_add_neg,neg_neg,zero_add,sub_add_cancel,add_neg_cancel_right,neg_add_cancel_right] using (inv_sqrt_integrable (sub_nonneg.mpr hbc.le)).comp_add_right (-b)
  have hH : IntervalIntegrable H volume a b := hcompL.const_mul _
  have hpoint (x : ℝ) (hx : x∈Ioo a b) : (∫ y in b..c,(g x-g y)^2/(y-x))≤H x := by
    have hx' : x∈Icc a b := ⟨hx.1.le,hx.2.le⟩
    have hden : ∀ y∈uIcc b c, y-x≠0 := fun y hy=>by
      rw [uIcc_of_le hbc.le] at hy;exact (sub_pos.mpr (hx.2.trans_le hy.1)).ne'
    have hf : IntervalIntegrable (fun y:ℝ=>(g x-g y)^2/(y-x)) volume b c :=
      (((continuous_const.sub hg).pow 2).continuousOn.div (continuous_id.sub continuous_const).continuousOn hden).intervalIntegrable
    let k := C^2/(2*Real.sqrt (b-x))
    have hnonneg : 0≤k := by unfold k;positivity
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo hbc.le hf (hcompR.const_mul k) (fun y hy => by
      have hy' : y∈Icc b c := ⟨hy.1.le,hy.2.le⟩
      have hs := pow_le_pow_left₀ (abs_nonneg _) (hbound x hx' y hy') 2
      rw [sq_abs] at hs
      have hu : 0<b-x := sub_pos.mpr hx.2
      have hv : 0<y-b := sub_pos.mpr hy.1
      have hr : 2*Real.sqrt (b-x)*Real.sqrt (y-b)≤y-x := by
        nlinarith only [sq_nonneg (Real.sqrt (b-x)-Real.sqrt (y-b)),Real.sq_sqrt hu.le,Real.sq_sqrt hv.le]
      have hpos : 0<2*Real.sqrt (b-x)*Real.sqrt (y-b) := by positivity
      refine (div_le_div_of_nonneg_right hs (sub_nonneg.mpr (hx.2.trans hy.1).le)).trans ?_
      have hd := div_le_div_of_nonneg_left (sq_nonneg C) hpos hr
      convert hd using 1
      unfold k
      field_simp [(Real.sqrt_pos.2 hu).ne',(Real.sqrt_pos.2 hv).ne'])
    rw [intervalIntegral.integral_const_mul] at hm
    have he : (∫ y in b..c,(Real.sqrt (y-b))⁻¹)=2*Real.sqrt (c-b) := by
      have he := intervalIntegral.integral_comp_add_right (f:=fun y:ℝ=>(Real.sqrt y)⁻¹) (a:=b) (b:=c) (-b)
      simp only [← sub_eq_add_neg,sub_self] at he
      rw [he,inv_sqrt_integral (sub_nonneg.mpr hbc.le)]
    rw [he] at hm
    refine hm.trans_eq ?_
    unfold H k
    field_simp [(Real.sqrt_pos.2 (sub_pos.mpr hx.2)).ne']
    ring
  have h := intervalIntegral.integral_mono_on_of_le_Ioo hab.le hi hH hpoint
  apply h.trans
  unfold H
  rw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ=>(Real.sqrt x)⁻¹) (a:=a) (b:=b) b
  rw [sub_self] at he
  rw [he,inv_sqrt_integral (sub_nonneg.mpr hab.le)]
  have hAM : 2*Real.sqrt (c-b)*Real.sqrt (b-a)≤(b-a)+(c-b) := by
    nlinarith only [sq_nonneg (Real.sqrt (c-b)-Real.sqrt (b-a)),Real.sq_sqrt (sub_nonneg.mpr hab.le),Real.sq_sqrt (sub_nonneg.mpr hbc.le)]
  exact (le_of_eq (by ring : C^2*Real.sqrt (c-b)*(2*Real.sqrt (b-a))=C^2*(2*Real.sqrt (c-b)*Real.sqrt (b-a)))).trans (mul_le_mul_of_nonneg_left hAM (sq_nonneg _))

#print axioms inv_sqrt_integral
#print axioms adjacent_rect
end EHReflect.Resolution.K497
