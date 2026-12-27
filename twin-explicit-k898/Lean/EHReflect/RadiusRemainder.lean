import EHReflect.RadiusFee

/-! Separate the small region, the two low-rank fees and the two existing high-rank tails. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Four Mirror

variable {β : Type*}

theorem point (r L : ℕ) (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) (w : Pair) :
    let d := gap j k J
    blend j k w - {w | Retain d w}.indicator (blend j k) w ≤
      Mirror.small j k J w + (fee d r L first last (sym j) w + fee d r L last first (approximant k) w) +
        (high d r first last w + high d r last first w) := by
  intro d
  have h₀ := add_nonneg (feeNN forwardFacing hρ.pos r L (sym j) w)
    (feeNN reverseFacing hρ.pos r L (approximant k) w)
  have h₁ := add_nonneg (high_nn d r first last w) (high_nn d r last first w)
  by_cases hw : d ≤ Limit.inner w
  · have hx : Mirror.small j k J w = 0 :=
      indicator_of_not_mem (show w ∉ {w | Limit.inner w < gap j k J} from not_lt.mpr hw) _
    rw [hx,zero_add]
    by_cases ho : Retain d w
    · rw [indicator_of_mem (show w ∈ {w | Retain d w} from ho),sub_self]
      exact add_nonneg h₀ h₁
    rw [indicator_of_not_mem (show w ∉ {w | Retain d w} from ho),sub_zero]
    apply (le_abs_self _).trans
    by_cases hl : (first w).length ≤ r ∧ (last w).length ≤ r
    · exact (Radius.low hρ hw ho hl.1 hl.2 j k).trans
        (le_add_of_nonneg_right h₁)
    exact (Mirror.high_pair (gap_range _ _ _).1 hw (by omega) j k).trans (le_add_of_nonneg_left h₀)
  · have hx : Mirror.small j k J w = |blend j k w| :=
      indicator_of_mem (show w ∈ {w | Limit.inner w < gap j k J} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))

theorem remainder (r L : ℕ) {q : Row β Pair} (hp : q.Pos)
    (j k J : ℕ) (hρ : Down 2 (gap j k J) (-L)) :
    let d := gap j k J
    q.eval (blend j k) - (trim d q).eval (blend j k) ≤
      q.eval (Mirror.small j k J) + (q.eval (fee d r L first last (sym j)) +
        q.eval (fee d r L last first (approximant k))) +
        (q.eval (high d r first last) + q.eval (high d r last first)) := by
  intro d
  rw [trim_eval,← eval_sub,← Row.add,← Row.add,← Row.add,← Row.add]
  exact Row.mono hp fun _ _ => Radius.point r L j k J hρ _

#print axioms point
#print axioms remainder

end EHReflect.Resolution.Radius
