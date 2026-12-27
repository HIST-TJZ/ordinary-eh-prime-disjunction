import EHReflect.MarginCut

/-! Only the shorter of the two complementary lengths is needed. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Moments Moments.Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

theorem flip (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ)
    (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1) (hd : 0 ≤ d) (ht : d ≤ s) :
    Fold.parent f s z (s-d) = Fold.parent f s z d := by
  have hx := Fold.skewInt hf hz hs le_rfl (hd.trans ht)
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (restrict_start hx le_rfl hd ht) (Fold.skewInt hf hz hs hd ht)
  rw [Fold.cancel] at h₁
  have hy := intervalIntegral.integral_comp_sub_left (a:=0) (b:=d) (Moments.skew f s z) s
  have hz' : (fun x => Moments.skew f s z (s-x)) = fun x => -Moments.skew f s z x := by
    funext x
    rw [Moments.skew,Moments.skew,sub_sub_cancel,neg_sub]
  rw [hz',intervalIntegral.integral_neg,sub_zero] at hy
  unfold Fold.parent
  linarith only [h₁,hy]

theorem minimum (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    s * |Fold.parent f s z d| ≤ 4*D*min d (s-d) + |Fold.half f s z d| +
      |Fold.half f s z (s-d)| := by
  rcases le_total d (s-d) with h'|h'
  · rw [min_eq_left h']; exact side_cost h hf ht hd hs
  have hh := side_cost h hf ht (sub_nonneg.mpr hs) (sub_le_self _ hd)
  rw [sub_sub_cancel,flip f s z d hf h.base.box h.base.le hd hs] at hh
  rw [min_eq_right h']
  linarith only [hh]

theorem short_initial (h : Flat f b C D s z) (hf : AllTests f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    |Fold.parent f s z d| ≤ 2*C*(s-d) := by
  unfold Fold.parent
  apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
  refine (integral_comparison_ae hs (int_abs (Fold.skewInt hf h.base.box h.base.le hd hs))
    (intervalIntegral.intervalIntegrable_const (2*C)) ?_).trans_eq ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hd le_rfl) h.base.skew_bd
  · rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

theorem begin_bound (h : Flat f b C D s z) (hf : AllTests f) (hC : 0 ≤ C)
    (hd : 0 ≤ d) (hs : d ≤ s) (hmin : min d (s-d) ≤ b) :
    |Fold.parent f s z d| ≤ 2*D := by
  have hh : |Fold.parent f s z d| ≤ 2*C*min d (s-d) := by
    rcases le_total d (s-d) with h'|h'
    · have ht := short_initial h hf (sub_nonneg.mpr hs) (sub_le_self _ hd)
      rw [sub_sub_cancel,flip f s z d hf h.base.box h.base.le hd hs] at ht
      rwa [min_eq_left h']
    rw [min_eq_right h']
    exact short_initial h hf hd hs
  exact hh.trans ((mul_le_mul_of_nonneg_left hmin (by positivity : 0 ≤ 2*C)).trans
    (by linarith only [h.large]))

#print axioms flip
#print axioms minimum
#print axioms short_initial
#print axioms begin_bound

end EHReflect.Resolution.Margin
