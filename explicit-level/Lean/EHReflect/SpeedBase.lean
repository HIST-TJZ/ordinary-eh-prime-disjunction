import EHReflect.GeoCost
import EHReflect.SpeedPrices

/-! The geometric cutoff can be enlarged by an extra rank factor at a cost logarithmic in the rank. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Geo

variable {L r a d : ℕ} {ρ : ℝ}

def grade (L a : ℕ) := 4*(L+6+2*a)+6100
def length (L a : ℕ) := order (L+a+2)
def load (L a d : ℕ) := (2:ℝ)^(grade L a + 1) / (((2^d:ℕ):ℝ)^2)

structure Params (L r a d : ℕ) : Prop where
  high : 9*L+6100 ≤ r
  bits : r ≤ 2^a
  large : grade L a ≤ d
  price : grade L a+16+3*a+2*L+2*r ≤ 2*d

theorem Params.first (h : Params L r a d) : 0 < r := by have := h.high;omega

theorem Params.ten (h : Params L r a d) : 10 ≤ d := by
  have := h.large
  unfold grade at this
  omega

theorem lengthCovers (h : Down 2 ρ (-L)) (ha : r ≤ 2^a) :
    4*(r:ℝ) ≤ (length L a:ℝ)*(ρ/2) := by
  have ht : 2^((L+a+2)+1) ≤ length L a := Nat.le_succ _
  have hd := down2 (length L a) ((L+a+2)+1) (by exact_mod_cast ht)
  have hu := (up2 4 2 (by norm_num) (by norm_num)).mul (up2 r a (by positivity) (by exact_mod_cast ha))
  exact hu.le (hd.mul (h.div (upBase le_rfl) (by norm_num))) (by omega)

theorem Params.fee (h : Params L r a d) :
    load L a d*(3*(length L a:ℝ)^2) < (1/2:ℝ)*evenBudget (scale r) := by
  have hx := (up2Pow (grade L a+1)).div ((down2Pow d).pow 2)
  have hy := (up2 3 2 (by norm_num) (by norm_num)).mul ((orderBound (L+a+2)).pow 2)
  have hu := (downOne (le_refl (2:ℝ))).div (upBase (le_refl (2:ℝ))) (by norm_num)
  have hv := hu.mul (reserve h.first h.bits)
  rw [load,length,Nat.cast_pow,Nat.cast_ofNat]
  apply (hx.mul hy).hi.trans_lt
  exact lt_of_lt_of_le (zpow_lt_zpow_right₀ (by norm_num : (1:ℝ)<2)
    (by have := h.price;norm_num only [Nat.cast_ofNat];omega)) hv.lo

#print axioms lengthCovers
#print axioms Params.fee

end EHReflect.Resolution.Speed
