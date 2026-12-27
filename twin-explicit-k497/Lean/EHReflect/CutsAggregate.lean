import EHReflect.CutsDefect
import EHReflect.CutsBound

/-! The total splitting error at rank n+1 grows at most as the square root of the rank. -/
noncomputable section
namespace EHReflect.Moments.Cuts
open Filter Topology MeasureTheory Set Finset


variable {n : ℕ} {f : Parts → ℝ} {C b s : ℝ} {z : Parts}

theorem lift_error {t : Parts} (hl : t.length = n+1) (hs : t.sum = 1) (f : Parts → ℝ) :
    liftSum n f t - f t = ∑ i ∈ range (n+1), defect i f t := by
  simp only [defect,mark,sum_sub_distrib,← sum_mul,liftSum]
  rw [← hl,coord_sum,hs,one_mul]

theorem sum_errors (h : Strong f b C s z) (ht : TailSym f) (hb : 0 < b) (hs : b ≤ s)
    (hC : 0 ≤ C) (hn : 0 < n) :
    ∀ᵐ t ∂simplex n 1, |liftSum n (scaled f s z) t - scaled f s z t| ≤
      5*C*√(b/s)*√((n:ℝ)+1) := by
  cases n with
  | zero => omega
  | succ n =>
    have hh : ∀ᵐ t ∂simplex (n+1) 1, ∀ i ∈ range (n+1),
        |defect (i+1) (scaled f s z) t| ≤ 4*C*√(b/s)*√(t.getD (i+1) 0) :=
      (eventually_all_finset _).mpr fun _ hi => other_bound h ht hb
        (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
    filter_upwards [hh,h.scaled_head (n+1),simplex_ae (n+1) 1,simplex_box (n+1) (le_refl (1:ℝ))]
      with t ht' hx hl hk
    have hr := roots hk.2 hk.1 hl.2.2
    rw [sum_range_succ'] at hr
    have hp := div_pos hb h.pos
    have hu := (div_le_one h.pos).mpr hs
    have hp' : b/s ≤ √(b/s) := by nlinarith [Real.sqrt_pos.mpr hp,Real.sq_sqrt hp.le]
    have hu' : 1 ≤ √(((n+1:ℕ):ℝ)+1) := by
      exact Real.le_sqrt_of_sq_le (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hz : |defect 0 (scaled f s z) t| ≤ C*√(b/s)*√(((n+1:ℕ):ℝ)+1) :=
      hx.trans ((mul_le_mul_of_nonneg_left hp' hC).trans (le_mul_of_one_le_right (by positivity) hu'))
    rw [lift_error hl.1 hl.2.2]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [sum_range_succ']
    have hy := sum_le_sum ht'
    rw [← mul_sum] at hy
    have hy' := (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hr
    have hv := hy.trans (mul_le_mul_of_nonneg_left hy' (by positivity))
    linarith only [hz,hv]

#print axioms lift_error
#print axioms sum_errors

end EHReflect.Moments.Cuts
