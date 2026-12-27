import EHReflect.MarginEdge

/-! Every child integral has a final interval which returns to the preceding scale. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Moments Moments.Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

variable {A B t r : ℝ}

theorem strip {g : ℝ → ℝ} (hr : 0 ≤ r) (hh : r ≤ t)
    (hi : IntervalIntegrable g volume 0 t)
    (ha : ∀ᵐ u ∂volume.restrict (Ioo 0 t), |g u| ≤ A)
    (hb : ∀ᵐ u ∂volume.restrict (Ioo 0 t), t-r ≤ u → |g u| ≤ B) :
    |∫ u in (0:ℝ)..t, g u| ≤ A*(t-r) + B*r := by
  have hm := sub_nonneg.mpr hh
  have hp := sub_le_self t hr
  have h₁ := restrict_start hi le_rfl hm hp
  have h₂ := restrict_start hi hm hp le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (intervalIntegral.abs_integral_le_integral_abs hm).trans
    refine (integral_comparison_ae hm (int_abs h₁)
      (intervalIntegral.intervalIntegrable_const A) ?_).trans_eq ?_
    · rw [← restrict_Ioo_eq_restrict_Ioc]
      exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hp) ha
    · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]
  · apply (intervalIntegral.abs_integral_le_integral_abs hp).trans
    refine (integral_comparison_ae hp (int_abs h₂)
      (intervalIntegral.intervalIntegrable_const B) ?_).trans_eq ?_
    · rw [← restrict_Ioo_eq_restrict_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hm le_rfl) hb,
        ae_restrict_mem measurableSet_Ioo] with u hu hx
      exact hu hx.1.le
    · rw [intervalIntegral.integral_const,smul_eq_mul,sub_sub_cancel,mul_comm]

def Local (f : Parts → ℝ) (b C D t A : ℝ) : Prop :=
  ∀ {s : ℝ} {z : Parts} {d : ℝ}, Flat f b C D s z → 0 ≤ d → d ≤ s →
     min d (s-d) ≤ t → |Fold.parent f s z d| ≤ A

theorem child_bound (h : Flat f b C D s z) (hf : AllTests f)
    (hd : 0 ≤ d) (hs : d ≤ s)
    (hmin : min d (s-d) ≤ 2*t) (hr : 0 ≤ r) (hrt : r ≤ t) (hrs : r ≤ s-d)
    (ha : Local f b C D (2*t) A) (hb : Local f b C D t B) :
    |Fold.half f s z d| ≤ A*(s-d-r) + B*r := by
  have hx := (Fold.pull hf h.base.box h.base.le hd hs).2
  rw [Fold.half,hx.2]
  apply strip hr hrs hx.1
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo le_rfl (sub_le_self s hd)) h.child,ae_restrict_mem measurableSet_Ioo]
      with u hu hv
    apply ha hu hd (by linarith only [hv.2])
    exact (min_le_min_left d (show s-u-d ≤ s-d by linarith only [hv.1])).trans hmin
  · filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioo_subset_Ioo le_rfl (sub_le_self s hd)) h.child,ae_restrict_mem measurableSet_Ioo]
      with u hu hv
    intro hlast
    apply hb hu hd (by linarith only [hv.2])
    exact (min_le_right _ _).trans (by linarith only [hlast,hrt])

#print axioms strip
#print axioms child_bound

end EHReflect.Resolution.Margin
