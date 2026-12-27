import EHReflect.K497K2Base
import EHReflect.K497K1GridBound
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Set Finset
set_option maxHeartbeats 2000000
theorem inv_sq_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ y in a..b,1/y^2)=1/a-1/b := by
  have hh := integral_zpow (a:=a) (b:=b) (n:=(-2:ℤ)) (Or.inr ⟨by decide,
    fun hz=>by rw [uIcc_of_le hab] at hz;linarith only [hz.1,ha]⟩)
  norm_num at hh
  norm_num [one_div] at hh ⊢
  convert hh using 1; ring
theorem reciprocal_square_rect {a b c d : ℝ} (hab : a<b) (hbc : b<c) (hcd : c<d) :
    (∫ x in a..b,∫ y in c..d,1/(y-x)^2)≤(d-c)*(b-a)/((c-b)*(d-a)) := by
  have hca : 0<c-a := by linarith
  have hcb : 0<c-b := sub_pos.mpr hbc
  have hda : 0<d-a := by linarith
  have hdb : 0<d-b := by linarith
  have hInner (x : ℝ) (hx : x∈Icc a b) :
      (∫ y in c..d,1/(y-x)^2)=1/(c-x)-1/(d-x) := by
    have he := intervalIntegral.integral_comp_add_right (f:=fun y:ℝ=>1/y^2) (a:=c) (b:=d) (-x)
    simp only [←sub_eq_add_neg] at he
    rw [he,inv_sq_integral (by linarith only [hx.2,hbc]) (by linarith only [hcd])]
  have hF : IntervalIntegrable (fun x:ℝ=>1/(c-x)) volume a b :=
    (continuous_const.continuousOn.div ((continuous_const.sub continuous_id).continuousOn)
      (fun x hx=>by rw [uIcc_of_le hab.le] at hx;have hh := hx.2.trans_lt hbc;exact sub_ne_zero.mpr (ne_of_gt hh))).intervalIntegrable
  have hG : IntervalIntegrable (fun x:ℝ=>1/(d-x)) volume a b :=
    (continuous_const.continuousOn.div ((continuous_const.sub continuous_id).continuousOn)
      (fun x hx=>by rw [uIcc_of_le hab.le] at hx;have hh := hx.2.trans_lt (hbc.trans hcd);exact sub_ne_zero.mpr (ne_of_gt hh))).intervalIntegrable
  have he : (∫ x in a..b,∫ y in c..d,1/(y-x)^2)=∫ x in a..b,1/(c-x)-1/(d-x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hab.le] at hx
    exact hInner x hx
  rw [he,intervalIntegral.integral_sub hF hG,
    intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ=>1/x) (a:=a) (b:=b) c,
    intervalIntegral.integral_comp_sub_left (f:=fun x:ℝ=>1/x) (a:=a) (b:=b) d,
    integral_one_div_of_pos hcb hca,integral_one_div_of_pos hdb hda]
  rw [←Real.log_div (div_ne_zero hca.ne' hcb.ne') (div_ne_zero hda.ne' hdb.ne')]
  have hratio : (c-a)/(c-b)/((d-a)/(d-b))=1+(d-c)*(b-a)/((c-b)*(d-a)) := by
    field_simp [hcb.ne',hda.ne',hdb.ne'];ring
  rw [hratio]
  exact (Real.log_le_sub_one_of_pos (by have hh : 0≤(d-c)*(b-a)/((c-b)*(d-a)) := div_nonneg (mul_nonneg (sub_nonneg.mpr hcd.le) (sub_nonneg.mpr hab.le)) (mul_nonneg hcb.le hda.le);linarith)).trans_eq (by ring)

theorem rect_sq_cap {g h : ℝ→ℝ} (hg : ∀ x,HasDerivAt g (h x) x) (hh : Continuous h)
    (hK : Continuous (Function.uncurry (K2 h))) {N i j : ℕ} (hN : 0<N) (hij : i+1<j)
    {C : ℝ} (_hC : 0≤C)
    (hgap : ∀ x∈Icc (cell N i) (cell N (i+1)),∀ y∈Icc (cell N j) (cell N (j+1)),|g x-g y|≤C) :
    rectCost2 (K2 h) N i j≤C^2/((j:ℝ)-i-1)/((j:ℝ)-i+1) := by
  let a := cell N i
  let b := cell N (i+1)
  let c := cell N j
  let d := cell N (j+1)
  have hab : a<b := cell_strict hN (Nat.lt_succ_self i)
  have hbc : b<c := cell_strict hN hij
  have hcd : c<d := cell_strict hN (Nat.lt_succ_self j)
  have hOuter : IntervalIntegrable (fun x=>∫ y in c..d,(C^2)*(1/(y-x)^2)) volume a b := by
    have hc : ContinuousOn (fun p : ℝ×ℝ=>C^2*(1/(p.2-p.1)^2)) (Icc a b ×ˢ Icc c d) := by
      apply continuous_const.continuousOn.mul
      apply continuous_const.continuousOn.div ((continuous_snd.sub continuous_fst).pow 2).continuousOn
      intro p hp
      exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt ((hp.1.2.trans_lt hbc).trans_le hp.2.1)))
    have hint : IntegrableOn (fun p : ℝ×ℝ=>C^2*(1/(p.2-p.1)^2)) (Icc a b ×ˢ Icc c d) (volume.prod volume) := hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    unfold IntegrableOn at hint
    rw [←Measure.prod_restrict] at hint
    simp_rw [←int_Icc hcd.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab.le).mpr hint.integral_prod_left
  unfold rectCost2
  refine (intervalIntegral.integral_mono_on hab.le (outer_rect_general hK hab.le hcd.le) hOuter ?_).trans ?_
  · intro x hx
    have hc : Continuous (K2 h x) := hK.comp (continuous_const.prodMk continuous_id)
    have hInv : ContinuousOn (fun y:ℝ=>C^2*(1/(y-x)^2)) (uIcc c d) := by
      apply continuous_const.continuousOn.mul
      apply continuous_const.continuousOn.div ((continuous_id.sub continuous_const).pow 2).continuousOn
      intro y hy
      rw [uIcc_of_le hcd.le] at hy
      exact pow_ne_zero _ (sub_ne_zero.mpr (ne_of_gt ((hx.2.trans_lt hbc).trans_le hy.1)))
    refine intervalIntegral.integral_mono_on hcd.le (hc.intervalIntegrable c d) hInv.intervalIntegrable ?_
    intro y hy
    have hxy : x<y := (hx.2.trans_lt hbc).trans_le hy.1
    unfold K2
    rw [ddAvg_eq hg hh hxy.ne,div_pow]
    have hh' := pow_le_pow_left₀ (abs_nonneg _) (hgap x hx y hy) 2
    rw [sq_abs] at hh'
    have he : (g y-g x)^2=(g x-g y)^2 := by ring
    rw [he]
    exact (div_le_div_of_nonneg_right hh' (sq_nonneg _)).trans_eq (by ring)
  simp_rw [intervalIntegral.integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (reciprocal_square_rect hab hbc hcd) (sq_nonneg C)).trans_eq ?_
  have he1 : b-a=1/(N:ℝ) := cell_width N i
  have he2 : d-c=1/(N:ℝ) := cell_width N j
  have he3 : c-b=((j:ℝ)-i-1)/N := by dsimp only [a,b,c,d,cell];push_cast;ring
  have he4 : d-a=((j:ℝ)-i+1)/N := by dsimp only [a,b,c,d,cell];push_cast;ring
  rw [he1,he2,he3,he4]
  field_simp

#print axioms reciprocal_square_rect
#print axioms rect_sq_cap
end EHReflect.Resolution.K497
