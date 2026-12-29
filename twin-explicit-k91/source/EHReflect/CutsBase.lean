import EHReflect.SpeedCost

/-! New scale conditions matching the fourth-power endpoint error. -/
noncomputable section
namespace EHReflect.Resolution.Adjacent
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Geo Speed

variable {L r a d : ℕ} {ρ : ℝ}

def load8 (L a d : ℕ) := (2:ℝ)^(Speed.grade L a + 1) / (((2^d:ℕ):ℝ)^8)

structure Good (L r a d : ℕ) : Prop where
  high : 9*L+6100 ≤ r
  bits : r ≤ 2^a
  large : L+a+6104 ≤ d
  price : Speed.grade L a+16+3*a+2*L+2*r ≤ 8*d

theorem Good.first (h : Good L r a d) : 0 < r := by have := h.high;omega

theorem Good.ten (h : Good L r a d) : 10 ≤ d := by
  have := h.large
  omega

theorem Good.fee (h : Good L r a d) :
    load8 L a d*(3*(Speed.length L a:ℝ)^2) < (1/2:ℝ)*evenBudget (scale r) := by
  have hx := (up2Pow (Speed.grade L a+1)).div ((down2Pow d).pow 8)
  have hy := (up2 3 2 (by norm_num) (by norm_num)).mul ((orderBound (L+a+2)).pow 2)
  have hu := (downOne (le_refl (2:ℝ))).div (upBase (le_refl (2:ℝ))) (by norm_num)
  have hv := hu.mul (reserve h.first h.bits)
  rw [load8,Speed.length,Nat.cast_pow,Nat.cast_ofNat]
  apply (hx.mul hy).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by have := h.price;norm_num only [Nat.cast_ofNat];omega)) hv.lo

#print axioms Good.fee

end EHReflect.Resolution.Adjacent
