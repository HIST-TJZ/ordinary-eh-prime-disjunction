import EHReflect.RadiusMesh

/-! Truncating the partner rank permits a larger opposite cutoff than the smallest coordinate of the partner itself. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Opposite Speed

variable {β : Type*} {a c : Pair → Parts} {ρ b : ℝ} {g : Parts → ℝ}

def localGain (ρ b : ℝ) (r : ℕ) (a c : Pair → Parts) (g : Parts → ℝ) : Pair → ℝ :=
  {w | (a w).length ≤ r ∧ ρ ≤ least (a w) ∧ b ≤ least (c w)}.indicator (fun w => g (a w))

theorem local_le (r : ℕ) (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1)
    (hg : ∀ t, 0 ≤ g t) (w : Pair) (hs : |(a w).sum-1| ≤ 1/2) :
    localGain ρ b r a c g w ≤ ∑ n ∈ range r, Speed.piece ρ b a c g n w := by
  have hp := fun n (_ : n ∈ range (r)) => piece_nn (b:=b) hρ ha hg n w
  by_cases hx : w ∈ {w | (a w).length ≤ r ∧ ρ ≤ least (a w) ∧ b ≤ least (c w)}
  · rw [localGain,indicator_of_mem hx]
    have hl : (a w).length ≤ r := hx.1
    have hn : (a w).length ≠ 0 := by
      intro hz
      rw [List.length_eq_zero_iff.mp hz,List.sum_nil] at hs
      norm_num at hs
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero hn
    apply le_trans _ (single_le_sum hp (mem_range.mpr (show n < r by omega)))
    have h₂ : 2*(ρ/2) ≤ least (a w) := by linarith only [hx.2.1]
    rw [Speed.piece,marked,if_pos e,square_rough hb hb' hx.2.2,mul_one,
      recover (half_pos hρ) (by linarith only [hρ']) h₂ e]
  · rw [localGain,indicator_of_not_mem hx]
    exact sum_nonneg hp

theorem local_sum (k : ℕ) {r : Row β Pair} (hr : r.Pos) (hs : Holds r (fun w => |(a w).sum-1| ≤ 1/2))
    (ha : Facing a c) (hρ : 0 < ρ) (hρ' : ρ ≤ 1) (hb : 0 < b) (hb' : b ≤ 1) (hg : ∀ t, 0 ≤ g t) :
    r.eval (localGain ρ b k a c g) ≤ ∑ n ∈ range (k), r.eval (Speed.piece ρ b a c g n) := by
  unfold Row.eval
  rw [sum_comm (s:=range (k))]
  apply sum_le_sum
  intro j hj
  by_cases hw : r.w j = 0
  · simp only [hw,zero_mul,sum_const_zero,le_refl]
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (local_le k ha hρ hρ' hb hb' hg _ (hs j hj hw)) (hr j hj)

#print axioms local_le
#print axioms local_sum

end EHReflect.Resolution.Radius
