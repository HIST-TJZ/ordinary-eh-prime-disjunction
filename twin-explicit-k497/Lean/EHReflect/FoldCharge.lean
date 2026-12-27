import EHReflect.FoldReflect

/-! A linear envelope controls both children with total mass one and mean remaining length at most three quarters. -/
noncomputable section
namespace EHReflect.Moments.Fold
open MeasureTheory Set Filter Topology Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

theorem initial (h : Flat f b C D s z) (hf : AllTests f) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : d ≤ s) : |parent f s z d| ≤ 2*C*s := by
  have hi := skewInt hf h.base.box h.base.le hd hs
  apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
  refine (integral_comparison_ae hs (int_abs hi)
    (intervalIntegral.intervalIntegrable_const (2*C)) ?_).trans ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hd le_rfl) h.base.skew_bd
  · rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (sub_le_self _ hd) (by positivity)

theorem linearBound {A B : ℝ} (h : Flat f b C D s z) (hf : AllTests f)
    (hd : 0 ≤ d) (hs : d ≤ s)
    (ih : ∀ (t : ℝ) (y : Parts), Flat f b C D t y → d ≤ t →
      |parent f t y d| ≤ A + B*t) :
    |half f s z d| ≤ A*(s-d) + B*(s^2-d^2)/2 := by
  have h₀ := (pull hf h.base.box h.base.le hd hs).2
  have ht := sub_nonneg.mpr hs
  have hx := sub_le_self s hd
  have hc : Continuous (fun u : ℝ => A + B*(s-u)) :=
    continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  rw [half,h₀.2]
  apply (intervalIntegral.abs_integral_le_integral_abs ht).trans
  refine (integral_comparison_ae ht (int_abs h₀.1) (hc.intervalIntegrable _ _) ?_).trans_eq ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    have hh := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hx) h.child
    filter_upwards [hh,ae_restrict_mem measurableSet_Ioo] with u hu hh'
    exact ih (s-u) (u::z) hu (by linarith only [hh'.2])
  · have hv : Continuous (fun u : ℝ => B*(s-u)) :=
      continuous_const.mul (continuous_const.sub continuous_id)
    rw [intervalIntegral.integral_add (intervalIntegral.intervalIntegrable_const A)
        (hv.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_const s)
          ((show Continuous (fun u : ℝ => u) from continuous_id).intervalIntegrable _ _), integral_id,
        intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul]
    ring

theorem merge {A B : ℝ} (hB : 0 ≤ B) (D s d : ℝ) :
    4*D*s + (A*(s-d)+B*(s^2-d^2)/2) + (A*(s-(s-d))+B*(s^2-(s-d)^2)/2)
      ≤ s*((A+4*D) + (B*(3/4))*s) := by
  have hh := mul_nonneg hB (sq_nonneg (2*d-s))
  linarith only [hh]

#print axioms initial
#print axioms linearBound
#print axioms merge
end EHReflect.Moments.Fold
