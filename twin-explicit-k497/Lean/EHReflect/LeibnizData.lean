import EHReflect.LeibnizBill

/-! An independent board identity and polynomial estimate at any permitted sieve width. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Opposite Separate

variable {m z I p t u w G q L i : ℕ} {β : Type*} {v : Ultrafilter ℕ}
  {T : Tables β} {s : Bool} {g c : Parts → ℝ}

theorem Account.forward (h : Account m z I p t u w G q)
    (he : Evidence v newRates (rad (posIndex p)) T)
    (ho : Other v T newRates (Weighted.sieve u))
    (hg : FrontData v T newRates s (2^m) g) :
    (∫ x, g x ∂simplex 2 1) / switchWindow (band (2^z)) ≤ Four.dy (q+1) := by
  have hm := pairGe h.bulk
  have hp := pairGe h.fine
  have hz := pairGe h.window
  have hj := (switchWindow_bounds (band_pos hz) (band_limit hz)).1
  refine (div_le_iff₀ hj).mpr (le_trans ?_ h.payment)
  refine improvedTransfer he ho hm hp (depth_binary h.depth) (indexWidth p).le
    (Four.dy_pos u) h.tinyWidth ?_ ?_ (sieveLo u).pos ?_ (by positivity)
    (Four.dy_pos t) h.thread ?_ hg
  · exact (Weighted.wide p).le (downDy u) (by have := h.index;omega)
  · exact (upDy u).le (deep m) (by have := h.thin;omega)
  · exact div_le_div_of_nonneg_left (Four.dy_pos u).le (by norm_num) (by norm_num)
  · exact ((up2 4 2 (by norm_num) (by norm_num)).mul (sieveHi u)).le
      (downDy t) (by have := h.spacing;omega)


theorem revisedRear {S : ℕ → ℕ} (hp : 1 ≤ p)
    (hl : EHAt (level (posIndex p))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i)) (s : Bool)
    (hm : 1 ≤ m) (hz : 1 ≤ z) (hd : rad (posIndex p) ≤ width (2^m)) :
    let T := reflectTables v S
    Fixed v (T.switched (2^z)) (choice s) (choice (!s)) (width (2^m)) (2*band (2^z))
        (T.mean (2^m)) newRates.A ∧
    ∀ᶠ i in (v : Filter ℕ), linked (T.forward s i) (T.switched (2^z) i) (choice s) (choice (!s))
      (width (2^m)) (band (2^z)) := by
  intro T
  have hz' := pairGe hz
  constructor
  · exact at_width planCosts (indexGe hp) hl hS hX (.reverse s (band (2^z)))
      ⟨band_pos hz',band_limit hz'⟩ (width_pos (pairGe hm))
      (by change joint m z < 1/12;rw [joint];linarith only [width_tiny (pairGe hm),band_tiny hz']) hd
  · exact Eventually.of_forall fun i =>
      (board (S i)).exact_link s _ (band_pos hz') (band_limit hz')

#print axioms Account.forward
#print axioms revisedRear
end EHReflect.Resolution.Leibniz
