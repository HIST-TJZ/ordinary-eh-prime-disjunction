import EHReflect.MarkedRange
import EHReflect.EndBudget

/-! Uniform bounds for the cost of the two endpoints. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset Filter Topology

structure Band (o : Mode) (X m : ℕ) : Prop extends Sift o X m where
  mark_mem : m ∈ o.multipliers X
  high : Real.log X ≤ 2*Real.log (o.leftEnd X m)
  multi : GoodBase (X)
  window : Window X (pre X)
  logpos : 0 < Real.log X

variable {o : Mode} {X m : ℕ}

theorem Allowed.band (h : o.Allowed) :
    ∀ᶠ X in atTop, GoodBase (X) → ∀ m ∈ o.multipliers X, o.Band X m := by
  filter_upwards [h.location,h.multiplier_clear,window_eventual,
    pre_ratio.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    log_top.eventually (eventually_gt_atTop 0),
    log_top.eventually (eventually_ge_atTop (3*Real.log 4))] with X ha hb hw hp hL h₁
  intro hX m hm
  have hh := ha hX m hm
  have hl : Real.log X ≤ 2*Real.log (o.leftEnd X m) := by
    linarith only [hh.log_lower hm hL,mul_le_mul_of_nonneg_right h.loss_le hL.le,h₁]
  refine ⟨⟨hh,hb m hm,?_⟩,hm,hl,hX,hw,hL⟩
  have he := (Real.log_le_log_iff hw.pos (show (0:ℝ)<o.leftEnd X m by
    exact_mod_cast hh.left_pos)).mp (by linarith only [(div_lt_iff₀ hL).mp hp,hl])
  exact_mod_cast he

theorem Location.right_pos (h : o.Location X m) : 0 < o.rightEnd X m :=
  h.left_pos.trans_le h.end_bounds.2.1

theorem Location.size (h : o.Location X m) : (o.rightEnd X m:ℝ) ≤ (X:ℝ)/m := by
  rw [le_div_iff₀' (show (0:ℝ)<m by exact_mod_cast h.pos)]
  exact_mod_cast h.end_bounds.2.2

theorem Location.vol_le (h : o.Location X m) : o.volume X m ≤ (X:ℝ)/m :=
  (sub_le_self _ (Nat.cast_nonneg (o.leftEnd X m))).trans h.size

theorem Band.fees_le (h : o.Band X m) (k j : ℕ) :
    o.fees X m k j ≤ 2*endBudget k (j+2) X*(X/m) := by
  have ht := h.toLocation.end_bounds.2.1
  have hr := h.toLocation.upper
  have he : Real.log (o.leftEnd X m) ≤ Real.log (o.rightEnd X m) :=
    Real.log_le_log (by exact_mod_cast h.toLocation.left_pos) (by exact_mod_cast ht)
  have hl := h.high
  have hu := endBudget_apply k (j+2) h.toLocation.right_pos hr (by linarith)
  have hv := endBudget_apply k (j+2) h.toLocation.left_pos (ht.trans hr) hl
  have hn := endBudget_nn k (j+2) X
  have hx : (o.leftEnd X m:ℝ) ≤ X/m :=
    (show (o.leftEnd X m:ℝ) ≤ o.rightEnd X m by exact_mod_cast ht).trans h.toLocation.size
  rw [fees]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h.toLocation.size hn,mul_le_mul_of_nonneg_left hx hn]

def bandCost (k j X : ℕ) :=
  4*endBudget k (j+2) X + 2*smallTail X*logOne X^(2^(j+1))

theorem bandCost_nn (k j X : ℕ) : 0 ≤ bandCost k j X := by
  have := endBudget_nn k (j+2) X
  have := smallTail_nn X
  have := logOne_pos X
  unfold bandCost
  positivity

theorem bandCost_rapid {k : ℕ} (he : EHAt k) (j : ℕ) : Rapid (bandCost k j) :=
  ((Slow.constant 4).times (endBudget_rapid he (j+2))).plus
    (((Slow.constant 2).times tail_rapid).mul (Slow.log.pow _))

theorem Band.block_le (h : o.Band X m) (k j : ℕ) :
    o.blockBound X m k j ≤ bandCost k j X * (X/m) := by
  have hn := smallTail_nn X
  have hp := logOne_pos X
  have hh := mul_le_mul_of_nonneg_right h.toLocation.vol_le
    (show 0 ≤ 2*smallTail X*logOne X^(2^(j+1)) by positivity)
  unfold blockBound bandCost
  linarith only [hh,h.fees_le k j]

#print axioms Allowed.band
#print axioms Band.block_le
#print axioms bandCost_rapid
end EHReflect.Arithmetic.Mode
