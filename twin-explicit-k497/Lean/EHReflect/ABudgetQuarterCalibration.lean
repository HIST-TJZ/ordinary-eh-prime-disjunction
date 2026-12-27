import EHReflect.SeparateCost

/-! The physical bandwidth of the shifted column determines its own stopping depth. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetCalibration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Weighted Separate Path Moments Moments.Completion

variable {b d C A M : ℝ} {a f : Parts → ℝ} {n m : ℕ}

def shiftedBudget (A : ℝ) : ℝ := 3240000*A

theorem calibratedQuarter (ha : Completion a M b (2*d) A)
    (hA : 0 ≤ A) (hb : 0 < b) (hd : 4*b ≤ d) :
    Almost (fun t => |error (signed M a) t| ≤ shiftedBudget A * (d/b)) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ shiftedBudget A * (d/b) * d) := by
  have hp : 0 < d := by linarith
  have h₀ : Moments.cutoff b (2*d) ≤ 9*d := by unfold Moments.cutoff;linarith
  have h₁ : 0 < Moments.cutoff b (2*d) := by unfold Moments.cutoff;positivity
  constructor
  · intro k
    filter_upwards [ha.small_signed hb (by positivity) hA k] with t ht
    refine ht.trans ?_
    unfold shiftedBudget
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [mul_le_mul_of_nonneg_left h₀ hA, mul_nonneg hA hp.le]
  · intro k
    filter_upwards [ha.small_twice hb (by positivity) hA k] with t ht
    refine ht.trans ?_
    unfold shiftedBudget
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hb.le
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₀ 2) hA
    linarith only [h₂]

theorem scale_cap_exact (n : ℕ) :
    Balanced.cap C b (n+n) = (2+8*(n:ℝ))*C*b := by
  unfold Balanced.cap
  push_cast
  ring

#print axioms scale_cap_exact

#print axioms calibratedQuarter
end EHReflect.Resolution.ABudgetCalibration
