import EHReflect.SeparateCost

/-! The physical bandwidth of the shifted column determines its own stopping depth. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetCalibration
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Tower Tilt
open scoped ContDiff

open Weighted Separate Path Moments Moments.Completion

variable {b d C A M : ℝ} {a f : Parts → ℝ} {n m : ℕ}

theorem scale_cap (hC : 0 ≤ C) (hb : 0 < b) {n : ℕ} (hn : n ≤ 1023) :
    Balanced.cap C b (n+n) ≤ 2^13 * C * b := by
  have hx : (n:ℝ) ≤ 1023 := by exact_mod_cast hn
  rw [Balanced.cap,Nat.cast_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [hx]) hC) hb.le

theorem calibrated (ha : Completion a M b (2*d) A)
    (hA : 0 ≤ A) (hb : 0 < b) (hd : b ≤ d) :
    Almost (fun t => |error (signed M a) t| ≤ budget A * (d/b)) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ budget A * (d/b) * d) := by
  have hp := hb.trans_le hd
  have h₀ : Moments.cutoff b (2*d) ≤ 12*d := by unfold Moments.cutoff;linarith
  have h₁ : 0 < Moments.cutoff b (2*d) := by unfold Moments.cutoff;positivity
  constructor
  · intro k
    filter_upwards [ha.small_signed hb (by positivity) hA k] with t ht
    refine ht.trans ?_
    unfold budget
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hb.le
    linarith only [mul_le_mul_of_nonneg_left h₀ hA, mul_nonneg hA hp.le]
  · intro k
    filter_upwards [ha.small_twice hb (by positivity) hA k] with t ht
    refine ht.trans ?_
    unfold budget
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ hb.le
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₁.le h₀ 2) hA
    linarith only [h₂]

theorem full_width (m : ℕ) : 1 ≤ 2^(64*m)*width (2^m) := by
  rw [width,rad,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul,Nat.mul_comm m,
    mul_one_div,div_self (by positivity)]

theorem full_band (z : ℕ) : 1 ≤ 2^(50*z)*band (2^z) := by
  rw [band,rad,Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,← pow_mul,Nat.mul_comm z,
    mul_one_div,div_self (by positivity)]

#print axioms scale_cap
#print axioms calibrated
#print axioms full_width
#print axioms full_band

end EHReflect.Resolution.ABudgetCalibration
