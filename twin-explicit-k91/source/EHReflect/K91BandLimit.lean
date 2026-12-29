import EHReflect.K91BandExact
import EHReflect.EdgeLimit
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

theorem triple_boundary91 (x : ℝ) : ∀ᵐ t ∂simplex 2 1, firstVal t ≠ x := by
  let p := {t | firstVal t=x}
  let f := p.indicator (fun _=>(1:ℝ))
  have hm : MeasurableSet p := firstVal_cont.measurable (measurableSet_singleton x)
  have hf : STest 3 f := (STest.const _ _).indicator hm
  have he : (∫ t,f t ∂simplex 2 1)=0 := by
    rw [hf.split zero_le_one le_rfl,←int_Ioo zero_le_one]
    apply integral_eq_zero_of_ae
    have h := (countable_singleton x).ae_not_mem (volume.restrict (Ioo 0 1))
    filter_upwards [h] with y hy
    unfold residual
    have hzero : (fun l=>f (y::l))=fun _=>0 := by
      funext l
      exact indicator_of_not_mem (show y::l∉p from fun he=>hy he) _
    rw [hzero,integral_zero]; rfl
  have he' : f=ᵐ[simplex 2 1] 0 := (integral_eq_zero_iff_of_nonneg
    (indicator_nonneg (fun _ _=>zero_le_one)) (hf.integrable le_rfl)).mp he
  filter_upwards [he'] with t ht
  intro hx
  exact one_ne_zero ((indicator_of_mem (show t∈p from hx) (fun _=>(1:ℝ))).symm.trans ht)

theorem triple_step_limit91 (x : ℝ) :
    ∀ᵐ t ∂simplex 2 1, ∀ᶠ j in atTop,stepDown j x t=stepAt x t ∧ stepUp j x t=stepAt x t := by
  filter_upwards [triple_boundary91 x] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · filter_upwards [clip_of_pos (sub_pos.mpr h)] with j hj
    simp only [and_self,stepDown,stepUp,stepAt,if_neg (not_lt.mpr h.le),
      clip_of_neg (sub_nonpos.mpr h.le),hj,sub_self]
  · filter_upwards [clip_of_pos (sub_pos.mpr h)] with j hj
    simp only [and_self,stepDown,stepUp,stepAt,if_pos h,clip_of_neg (sub_nonpos.mpr h.le),hj,sub_zero]

variable {d f : Parts→ℝ}
theorem step_dual91 (hd : STest 3 d) (hf : Continuous f) (x : ℝ)
    (s : ℕ→Parts→ℝ) (hs : ∀ j,Continuous (s j))
    (hb : ∀ j t,0≤s j t ∧ s j t≤1)
    (he : ∀ᵐ t ∂simplex 2 1,∀ᶠ j in atTop,s j t=stepAt x t) :
    Tendsto (fun j=>dual 2 d (fun t=>f t*s j t)) atTop
      (𝓝 (dual 2 d (fun t=>f t*stepAt x t))) := by
  apply tendsto_integral_of_dominated_convergence (fun t=>|d t*f t|)
  · exact fun j=>(hd.meas.mul (hf.mul (hs j)).measurable).aestronglyMeasurable
  · exact ((hd.mul (continuous_STest hf _)).integrable le_rfl).abs
  · intro j
    refine Eventually.of_forall fun t=>?_
    rw [Real.norm_eq_abs,←mul_assoc,abs_mul,abs_of_nonneg (hb j t).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb j t).2
  · filter_upwards [he] with t ht
    exact tendsto_const_nhds.congr' (ht.mono fun j hj=>by simp only [hj])

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Parts}

theorem edge91 (h : Realizes u R 2 d) (hd : STest 3 d)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos)
    (hf : Continuous f) (hf₀ : ∀ t,0≤f t) (x : ℝ) :
    Tendsto (fun i=>(R i).eval (fun t=>f t*stepAt x t)) u
      (𝓝 (dual 2 d (fun t=>f t*stepAt x t))) := by
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have hl := step_dual91 hd hf x (fun j=>stepDown j x) (fun j=>down_cont j x)
      (fun j t=>⟨(step_bounds j x t).1,(step_bounds j x t).2.1.trans
        ((step_bounds j x t).2.2.1.trans (step_bounds j x t).2.2.2)⟩)
      ((triple_step_limit91 x).mono fun _ ht=>ht.mono fun _ hh=>hh.1)
    obtain ⟨j,hj⟩ := (hl.eventually (lt_mem_nhds hy)).exists
    filter_upwards [hp,(h _ (hf.mul (down_cont j x))).eventually (lt_mem_nhds hj)] with i hi hh
    exact lt_of_lt_of_le hh (Row.mono hi fun b _=>
      mul_le_mul_of_nonneg_left (step_bounds j x _).2.1 (hf₀ _))
  · intro y hy
    have hl := step_dual91 hd hf x (fun j=>stepUp j x) (fun j=>up_cont j x)
      (fun j t=>⟨(step_bounds j x t).1.trans ((step_bounds j x t).2.1.trans
        (step_bounds j x t).2.2.1),(step_bounds j x t).2.2.2⟩)
      ((triple_step_limit91 x).mono fun _ ht=>ht.mono fun _ hh=>hh.2)
    obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hy)).exists
    filter_upwards [hp,(h _ (hf.mul (up_cont j x))).eventually (gt_mem_nhds hj)] with i hi hh
    exact lt_of_le_of_lt (Row.mono hi fun b _=>
      mul_le_mul_of_nonneg_left (step_bounds j x _).2.2.1 (hf₀ _)) hh

#print axioms triple_boundary91
#print axioms edge91
end EHReflect.Limit
