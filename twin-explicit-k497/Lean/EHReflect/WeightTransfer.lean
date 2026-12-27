import EHReflect.WeightBill

/-! Control every interior moment of an even switched rank at the selected grade. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Opposite

variable {m p t u w G q L i : ℕ} {β : Type*} {v : Ultrafilter ℕ}
  {T : Tables β} {s : Bool} {g c : Parts → ℝ}

theorem Budget.forward (h : Budget m p t u w G q)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Other v T numericRates (sieve u))
    (hg : FrontData v T numericRates s (2^m) g) :
    (∫ x, g x ∂simplex 2 1) / switchWindow (band (2^m)) ≤ Four.dy (q+1) := by
  have hm := pairGe h.bulk
  have hp := pairGe h.fine
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  refine (div_le_iff₀ hj).mpr (le_trans ?_ h.payment)
  refine Balance.transfer he ho hm hp (depth_binary h.depth) (indexWidth p).le
    (Four.dy_pos u) h.tinyWidth ?_ ?_ (sieveLo u).pos ?_ (by positivity)
    (Four.dy_pos t) h.thread ?_ hg
  · exact (wide p).le (downDy u) (by have := h.index;omega)
  · exact (upDy u).le (deep m) (by have := h.thin;omega)
  · exact div_le_div_of_nonneg_left (Four.dy_pos u).le (by norm_num) (by norm_num)
  · exact ((up2 4 2 (by norm_num) (by norm_num)).mul (sieveHi u)).le
      (downDy t) (by have := h.spacing;omega)

theorem Budget.even (h : Budget m p t u w G q)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Other v T numericRates (sieve u))
    (hg : FrontData v T numericRates s (2^m) g)
    (hc : RearData v T numericRates s (2^m) g c)
    {l : Word} (hl : 0 < l.length) (hv : 0 ∉ l) (ha : Even l.length)
    (hn : Up 2 (grade l:ℝ) G) : integralMom c l ≤ Four.dy q := by
  have hd := depth_binary (h.ordered.trans h.depth)
  have hx := balanced_bound hd (pairGe h.bulk) numericRates.nn hg.done hc.link hc.done hl hv ha
  refine hx.trans ((add_le_add (h.moment hn) (h.forward he ho hg)).trans_eq ?_)
  rw [Four.dy_succ,Four.low]
  ring

#print axioms Budget.forward
#print axioms Budget.even
end EHReflect.Resolution.Weighted
