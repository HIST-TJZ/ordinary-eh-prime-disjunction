import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
noncomputable section
namespace EHReflect.Resolution.K91
open Finset
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

theorem ceilLog_upper_raw {n : ℕ} (hn : 0<n) : n≤2^(Nat.log2 (2*n-1)) := by
  have h : 2*n-1 < 2^(Nat.log2 (2*n-1)+1) := Nat.lt_log2_self
  rw [pow_succ] at h
  omega

theorem log_upper_raw {n : ℕ} (hn : 0<n) : Real.log (n:ℝ)≤(7/10:ℝ)*(Nat.log2 (2*n-1):ℝ) := by
  have h := ceilLog_upper_raw hn
  have he := Real.log_le_log (by positivity : 0<(n:ℝ)) (by exact_mod_cast h : (n:ℝ)≤(2:ℝ)^(Nat.log2 (2*n-1)))
  rw [Real.log_pow] at he
  have h2 : Real.log (2:ℝ)≤7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  exact he.trans (by nlinarith only [mul_le_mul_of_nonneg_left h2 (show 0≤(Nat.log2 (2*n-1):ℝ) from Nat.cast_nonneg _)])


#print axioms ceilLog_upper_raw
#print axioms log_upper_raw
end EHReflect.Resolution.K91
