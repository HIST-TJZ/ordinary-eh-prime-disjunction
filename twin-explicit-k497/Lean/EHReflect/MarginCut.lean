import EHReflect.FoldIteration

/-! Cancel the shared part of two adjacent intervals before estimating their errors. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Moments Moments.Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

theorem prefix_price (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    |(∫ x in (0:ℝ)..d, Fold.weighted f s z x) -
      (∫ x in (0:ℝ)..d, descended f s z x)| ≤ 2*D*d := by
  have hi := restrict_start (Fold.pull hf h.base.box h.base.le le_rfl h.base.pos.le).1 le_rfl hd hs
  have hw := restrict_start (Fold.weightInt hf h.base.box h.base.le le_rfl h.base.pos.le) le_rfl hd hs
  rw [abs_sub_comm,← intervalIntegral.integral_sub hi hw]
  apply (intervalIntegral.abs_integral_le_integral_abs hd).trans
  refine (integral_comparison_ae hd (int_abs (hi.sub hw))
    (intervalIntegral.intervalIntegrable_const (2*D)) ?_).trans_eq ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo le_rfl hs) (Fold.near h hf ht)
  · rw [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_comm]

theorem side_cost (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    s * |Fold.parent f s z d| ≤ 4*D*d + |Fold.half f s z d| + |Fold.half f s z (s-d)| := by
  have hw := restrict_start (Fold.weightInt hf h.base.box h.base.le le_rfl h.base.pos.le) le_rfl hd hs
  have hi := restrict_start (Fold.pull hf h.base.box h.base.le le_rfl h.base.pos.le).1 le_rfl hd hs
  have hw' := intervalIntegral.integral_add_adjacent_intervals hw
    (Fold.weightInt hf h.base.box h.base.le hd hs)
  have hi' := intervalIntegral.integral_add_adjacent_intervals hi
    (Fold.pull hf h.base.box h.base.le hd hs).1
  rw [Fold.noBoundary hf h.base.box h.base.le h.base.pos.le] at hi'
  have h₁ := prefix_price h hf ht hd hs
  have h₂ := Fold.replace h hf ht (sub_nonneg.mpr hs) (sub_le_self _ hd)
  rw [show s * |Fold.parent f s z d| = |s * Fold.parent f s z d| by
    rw [abs_mul,abs_of_pos h.base.pos]]
  rw [Fold.reflect hf h.base.box h.base.le hd hs]
  unfold Fold.half
  rw [← hw']
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp h₁).2,(abs_le.mp h₂).1,hi',
      neg_le_abs (∫ x in d..s, descended f s z x),neg_le_abs (∫ x in s-d..s, descended f s z x)]
  · linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,hi',
      le_abs_self (∫ x in d..s, descended f s z x),le_abs_self (∫ x in s-d..s, descended f s z x)]

#print axioms prefix_price
#print axioms side_cost

end EHReflect.Resolution.Margin
