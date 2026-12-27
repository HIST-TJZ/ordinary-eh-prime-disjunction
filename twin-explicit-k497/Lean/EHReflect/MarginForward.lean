import EHReflect.MarginPay

/-! An independent board identity and polynomial estimate at any permitted sieve width. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open ShortShift (prices budgetMax faceMax oddMax fixed_boards otherRows)
open Weighted Opposite Separate Leibniz
open Thin (tail_paid real_ranks minimum_scope)

variable {m z I p u w q L i : ℕ} {v : Ultrafilter ℕ}
  {S : ℕ → ℕ} {s : Bool} {g c : Parts → ℝ}

theorem Schedule.forward (h : Schedule m z I p u w q)
    (hl : EHAt (level (posIndex p))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    (he : Evidence v prices (rad (posIndex p)) (reflectTables v S))
    (ho : Other v (reflectTables v S) prices (Weighted.sieve u))
    (hg : FrontData v (reflectTables v S) prices s (2^m) g) :
    (∫ x, g x ∂simplex 2 1) / switchWindow (band (2^z)) ≤ Four.dy (q+1) := by
  have hm := pairGe h.bulk
  have hp := pairGe h.fine
  have hz := pairGe h.window
  have hj := (switchWindow_bounds (band_pos hz) (band_limit hz)).1
  refine (div_le_iff₀ hj).mpr (le_trans ?_ h.payment)
  refine Thin.moving he ho hm hp (depth_binary h.depth) (indexWidth p).le
    (Four.dy_pos u) h.tinyWidth ?_ ?_ (sieveLo u).pos ?_ (by positivity)
    (Four.dy_pos u) h.thread ?_ ?_ ?_ (tail_paid h.limit) hg
  · exact (Weighted.wide p).le (downDy u) (by have := h.index;omega)
  · exact (upDy u).le (deep m) (by have := h.thin;omega)
  · exact div_le_div_of_nonneg_left (Four.dy_pos u).le (by norm_num) (by norm_num)
  · unfold Weighted.sieve
    linarith only [Four.dy_pos u]
  · have hd := h.coarseWidth.trans ((width_tiny hm).trans (by norm_num : (1:ℝ)/256 ≤ 1/64))
    exact Quadratic.wide_charge planCosts (supported (indexGe h.fine) hl hd) hS hX s (at_step hm)
      (Four.dy_pos u) h.tinyWidth
  · exact real_ranks (supported (indexGe h.fine) hl (minimum_scope h.fine)) hS hX
      (by have := h.limit; omega) (Thin.threshold u) ((sieveHi u).leOne (by omega)) s


#print axioms Schedule.forward
end EHReflect.Resolution.Margin
