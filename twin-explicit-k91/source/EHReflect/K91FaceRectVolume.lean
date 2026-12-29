import EHReflect.K91FaceRectLimit
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

theorem stepAt_meas91 (x : ℝ) : Measurable (stepAt x) :=
  Measurable.ite (measurableSet_lt measurable_const firstVal_cont.measurable) measurable_const measurable_const

theorem coordStep_meas91 (i : ℕ) (x : ℝ) : Measurable (coordStep91 i x) :=
  (stepAt_meas91 x).comp (bring_meas i)

theorem rectTest_STest91 (d r : ℝ) (i : ℕ) : STest 3 (rectTest91 d r i) := by
  refine ⟨((stepAt_meas91 d).mul (measurable_const.sub (stepAt_meas91 (2*d)))).mul
       (measurable_const.sub (coordStep_meas91 i r)),1,zero_le_one,?_⟩
  intro t ht hb
  have H := rectUpper_bounds91 1 d r i t
  rw [abs_of_nonneg H.1]
  exact H.2.1.trans H.2.2

theorem clipped_interval91 {s r : ℝ} (hs : 0≤s) (hr : 0≤r) :
    (∫ y in (0:ℝ)..s, (if y≤r then (1:ℝ) else 0))≤r := by
  rw [intervalIntegral.integral_of_le hs]
  have heq : (fun y : ℝ => if y≤r then (1:ℝ) else 0) =
      (Iic r).indicator (fun _=>1) := by
    funext y
    by_cases hy : y≤r
    · rw [if_pos hy,indicator_of_mem (show y∈Iic r from hy)]
    · rw [if_neg hy,indicator_of_not_mem (show y∉Iic r from hy)]
  rw [heq,integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
  have he : Iic r∩Ioc (0:ℝ) s=Ioc 0 (min r s) := by
    ext y
    simp [mem_Iic,mem_Ioc,le_min_iff,and_assoc,and_left_comm]
  rw [he,integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc]
  simp only [smul_eq_mul,mul_one,sub_zero,ENNReal.toReal_ofReal (le_min hr hs)]
  exact min_le_left _ _

theorem rectTest_slice91 {d r x y : ℝ} :
    rectTest91 d r 1 [x,y,1-x-y] =
      (if x∈Ioc d (2*d) then (1:ℝ) else 0)*(if y≤r then 1 else 0) := by
  unfold rectTest91 coordStep91 stepAt
  simp only [firstVal,bring,List.getD_cons_zero,List.getD_cons_succ]
  by_cases h1 : d<x <;> by_cases h2 : 2*d<x <;> by_cases h3 : r<y <;>
    simp [h1,h2,h3,mem_Ioc,not_lt.mp,not_le.mpr]

theorem rectTest_volume_one91 {d r : ℝ} (hd : 0≤d) (hu : 2*d≤1) (hr : 0≤r) :
    (∫ l, rectTest91 d r 1 l ∂simplex 2 1)≤d*r := by
  have hf := rectTest_STest91 d r 1
  rw [hf.two_split zero_le_one le_rfl]
  rw [intervalIntegral.integral_of_le zero_le_one]
  have hpoint : (fun x=>∫ y in (0:ℝ)..1-x,sliceTwo 0 1 (rectTest91 d r 1) x y)
    ≤ᵐ[volume.restrict (Ioc 0 1)] (Ioc d (2*d)).indicator (fun _=>r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hxs : 0≤1-x := sub_nonneg.mpr hx.2
    have he : (∫ y in (0:ℝ)..1-x,sliceTwo 0 1 (rectTest91 d r 1) x y)=
        ∫ y in (0:ℝ)..1-x,rectTest91 d r 1 [x,y,1-x-y] := by
      by_cases hzero : x=1
      · simp [hzero]
      have hpos : 0<1-x := by linarith [lt_of_le_of_ne hx.2 hzero]
      rw [←int_Ioo hxs,←int_Ioo hxs]
      apply setIntegral_congr_fun measurableSet_Ioo
      intro y hy
      unfold sliceTwo
      rw [simplex_atom (by linarith only [hy.2]),integral_dirac]
    rw [he]
    simp_rw [rectTest_slice91]
    by_cases hx' : x∈Ioc d (2*d)
    · rw [if_pos hx',indicator_of_mem hx']
      simp only [one_mul]
      exact clipped_interval91 hxs hr
    · rw [if_neg hx',indicator_of_not_mem hx']
      simp
  -- Outer integrability follows from the STest split and bounded residual.
  have hi := hf.split_int (s:=1) zero_le_one le_rfl
  have heq : (fun x=>∫ y in (0:ℝ)..1-x,sliceTwo 0 1 (rectTest91 d r 1) x y)=ᵐ[volume.restrict (Ioc 0 1)]
      residual 1 1 (rectTest91 d r 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    unfold residual
    exact ((hf.cons ⟨hx.1.le,hx.2⟩).split (by linarith [hx.2]) (by linarith [hx.1])).symm
  have hi' := hi.1.congr heq.symm
  have hj : Integrable ((Ioc d (2*d)).indicator (fun _=>r)) (volume.restrict (Ioc 0 1)) :=
    (integrable_const r).indicator measurableSet_Ioc
  refine (integral_mono_ae hi' hj hpoint).trans ?_
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc hd hu),integral_const,measureReal_def,Measure.restrict_apply_univ,Real.volume_Ioc]
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by linarith)]
  ring_nf
  exact le_rfl

theorem rectTest_volume_two91 {d r : ℝ} (hd : 0≤d) (hu : 2*d≤1) (hr : 0≤r) :
    (∫ l, rectTest91 d r 2 l ∂simplex 2 1)≤d*r := by
  -- swap the two non-head coordinates (hold first then bring).
  -- The exact permutation equality is established instead via a direct
  -- rank-two residual substitution y → 1−x−y in STest.rank_two.
  have hf := rectTest_STest91 d r 2
  have hg := rectTest_STest91 d r 1
  rw [hf.split zero_le_one le_rfl]
  have he : (∫ x in (0:ℝ)..1,residual 1 1 (rectTest91 d r 2) x)=
      ∫ x in (0:ℝ)..1,residual 1 1 (rectTest91 d r 1) x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    unfold residual
    rw [(hf.cons hx).rank_two (sub_nonneg.mpr hx.2) (by linarith [hx.1]),
        (hg.cons hx).rank_two (sub_nonneg.mpr hx.2) (by linarith [hx.1])]
    have he := intervalIntegral.integral_comp_sub_left (a:=(0:ℝ)) (b:=1-x)
      (fun y=>rectTest91 d r 1 [x,y,1-x-y]) (1-x)
    simp only [sub_self,sub_zero,sub_sub_cancel] at he
    rw [←he]
    apply intervalIntegral.integral_congr
    intro y _
    simp [rectTest91,coordStep91,stepAt,bring,firstVal]
  rw [he,← hg.split zero_le_one le_rfl]
  exact rectTest_volume_one91 hd hu hr

#print axioms rectTest_volume_one91
#print axioms rectTest_volume_two91
end EHReflect.Limit
