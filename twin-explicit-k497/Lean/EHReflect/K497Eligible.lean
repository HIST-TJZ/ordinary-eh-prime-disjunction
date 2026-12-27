import EHReflect.K497Schedule
import EHReflect.ThinHarmonic
import EHReflect.LevelPrimeQuadrature
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 3000
namespace EHReflect.Resolution.K497Integration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open Thin

def u0 : ℝ := Four.dy 278
def maj (x : ℝ) : ℝ := (max u0 x)⁻¹

theorem u0_pos : 0<u0 := Four.dy_pos _
theorem u0_le : u0≤τ/400 := by norm_num [u0,τ,Four.dy]
theorem u0_one : u0≤1 := Four.dy_le _
theorem maj_cont : Continuous maj := by
  unfold maj
  exact (continuous_const.max continuous_id).inv₀ fun x => ne_of_gt (u0_pos.trans_le (le_max_left _ _))
theorem maj_nn (x : ℝ) : 0≤maj x := inv_nonneg.mpr (u0_pos.trans_le (le_max_left _ _)).le
theorem maj_integral : (∫ x in (0:ℝ)..1,maj x) = 1+278*Real.log 2 := by
  have hi (a b : ℝ) : IntervalIntegrable maj volume a b := maj_cont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 u0) (hi u0 1)]
  have ha : (∫ x in (0:ℝ)..u0,maj x) = 1 := by
    calc
      _ = ∫ _ in (0:ℝ)..u0,u0⁻¹ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le u0_pos.le] at hx
        unfold maj
        rw [max_eq_left hx.2]
      _ = 1 := by rw [intervalIntegral.integral_const];simp [u0_pos.ne']
  have hb : (∫ x in u0..(1:ℝ),maj x) = 278*Real.log 2 := by
    calc
      _ = ∫ x in u0..(1:ℝ),x⁻¹ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le u0_one] at hx
        unfold maj
        rw [max_eq_right hx.1]
      _ = Real.log (1/u0) := integral_inv_of_pos u0_pos one_pos
      _ = _ := by
        rw [show (1/u0:ℝ)=2^278 by norm_num [u0,Four.dy],Real.log_pow]
        norm_num
  rw [ha,hb]

theorem eligible_eventual (he : EHAt (level fineIndex)) :
    ∀ᶠ X in atTop, (∑ p∈eligibleSet X (τ/400),1/(p:ℝ))≤200 := by
  have h := PrimeBand.limit_at_level he maj_cont (by norm_num : (0:ℝ)≤0)
    (by norm_num : (1:ℝ)≤1) (by norm_num : (0:ℝ)≤1)
  have hlt : (∫ x in (0:ℝ)..1,maj x)<200 := by
    rw [maj_integral]
    linarith [Real.log_two_lt_d9]
  filter_upwards [window_eventual,h.eventually (gt_mem_nhds hlt)] with X hX hsum
  have hx : ∑ p∈eligibleSet X (τ/400),1/(p:ℝ)≤PrimeBand.integral X 0 1 maj := by
    unfold PrimeBand.integral
    rw [PrimeBand.cut_all hX.log_pos]
    calc
      _ = ∑ p∈eligibleSet X (τ/400),primeWt X p*maj (coord X p) := by
        apply sum_congr rfl
        intro p hp
        have hlo := u0_le.trans (mem_filter.mp hp).2
        have hpos := u0_pos.trans_le hlo
        unfold primeWt maj
        rw [max_eq_right hlo]
        rw [mul_assoc,mul_inv_cancel₀ hpos.ne',mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (eligible_sub _ _) fun p hp _ =>
        mul_nonneg (mul_nonneg (by positivity) (coord_range hX.log_pos hp).1.le) (maj_nn _)
  exact hx.trans hsum.le

theorem eligible_large : ∀ᶠ X in atTop, ∀ p∈eligibleSet X (τ/400),1000≤p := by
  filter_upwards [window_eventual,(pre_log_top.eventually (eventually_ge_atTop (Real.log 1000)))] with X hw hX p hp
  have hh := mem_filter.mp hp
  have hp' := mem_filter.mp hh.1
  have ht : pre X≤p := by
    exact hp'.2.le
  have hn : (1000:ℝ)≤pre X := by
    rw [← Real.exp_log (by norm_num : (0:ℝ)<1000)]
    exact (Real.exp_le_exp.mpr hX).trans_eq (Real.exp_log (by exact_mod_cast hw.pos))
  exact_mod_cast hn.trans (by exact_mod_cast ht : (pre X:ℝ)≤p)

#print axioms eligible_eventual
#print axioms eligible_large
end EHReflect.Resolution.K497Integration
