import EHReflect.ThinBill

/-! Recover both even-rank controls on one and the same sequence of reflected prime boards. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open ShortShift (prices budgetMax faceMax oddMax fixed_boards otherRows)
open Weighted Opposite Separate Leibniz

variable {m z I p u w G q a : ℕ} {v : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem Account.both (d : Account m z I p u w G q a)
    (hl : EHAt (level (posIndex p))) (hS : Tendsto S v atTop)
    (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    (he : Evidence v prices (rad (posIndex p)) (reflectTables v S))
    (ho : Other v (reflectTables v S) prices (Weighted.sieve u)) :
    Coupling.Together v (reflectTables v S) m z G q a := by
  have h := d.base
  intro s
  have hm := pairGe h.bulk
  have hz := pairGe h.window
  have hd := h.coarseWidth
  obtain ⟨g,hg⟩ := front_exists he s hm hd
  have hp := he.rear s _ (at_step hz)
  obtain ⟨hh,hlink⟩ := ShortShift.rear h.fine hl hS hX s h.bulk h.window hd
  have hj := joint_pos h.bulk h.window
  obtain ⟨c,hf,hc⟩ := fixed_density hj hh.main (choice_facing s) hp.pos hp.unit
    hp.ordered hh.upper hh.poly
  have hy := he.front s
  have hu : 50*joint m z*Four.rankFactor 0 ≤ 1 := by
    norm_num [Four.rankFactor,joint]
    linarith only [width_tiny hm,band_tiny hz]
  have hv : 50*width (2^m)*Four.rankFactor 1 ≤ 1 := by
    norm_num [Four.rankFactor]
    linarith only [width_tiny hm]
  have hlink' := hg.family.link hf hy.unit hp.unit hy.pos (width_pos hm) hv (band_pos hz)
    (band_limit hz) hj hu hlink
  refine ⟨c,⟨_,hf⟩,hc.basic,?_⟩
  intro l ha hb hc' hn hr
  have hx := Coupling.joined (depth_binary (h.ordered.trans h.depth)) hm h.window h.ratio prices.nn
    hg.done hlink' hc ha hb hc' hn hr d.balanced
  refine hx.trans ((add_le_add (d.moment hn) (h.forward hl hS hX he ho hg)).trans_eq ?_)
  rw [Four.dy_succ,Four.low]
  ring

#print axioms Account.both
end EHReflect.Resolution.Thin
