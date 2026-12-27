import EHReflect.GeoPatch
import EHReflect.GeoCost
import EHReflect.GeoRetained

/-! The geometric polynomials are continuous tests on the original switched rows. Their moment comparisons are at the same fixed sieve widths. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {L r d a j k J : ℕ} {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}

theorem Choice.lowPaid (h : Choice L r a d) (f : Front j k J L)
    (he : Evidence u numericRates (rad (position (2^d))) T)
    (ho : Other u T numericRates (Opposite.sieve (2^d))) :
    OnlyLow u T (bulk (2^d)) (gap j k J) (scale r) r := by
  intro s n hn heven
  let z := (2:ℕ)^d
  have hx := budget h.box
  have hm := hx.m_ge
  have hd := firstWidth h.box
  have hd' := (lastWidth z).le
  obtain ⟨g,hg⟩ := front_exists he s hm hd
  obtain ⟨c,hc⟩ := rear_exists he hm hd hg
  have hp := he.rear s _ (at_step hm)
  have hρ := downGap f.order f.space
  have hs := (gap_range j k J).2
  have hb := h.rough hρ
  have h₀ : width (bulk z) ≤ gap j k J/2 := by
    linarith only [width_band hm,hb,hρ.pos]
  have h₁ : Four.rankFactor n ≤ (r:ℝ) := by rw [Four.rankFactor];exact_mod_cast (show n+1 ≤ r from hn)
  have h₂ := (mul_le_mul_of_nonneg_left h₁
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 50) (change_pos hm).le)).trans h.rank
  have ht := hc.family.exact hp.unit (change_pos hm) h₂ _ (probeCont (order L))
  refine patchBound (U:=2/(z:ℝ)) (choice_facing s) hs (width_pos hm) h₀ (orderOdd L)
    (orderLarge L) (orderCovers hρ) hn hp.pos ht ?_ (by positivity)
    (evenBudget_pos (scalePos h.first)).le (fee h.first h.bits h.price)
  apply evenProbe hg hc hn heven hm (by have := orderLarge L;omega)
  have hi := payPlain he ho hm hx.p_ge hd hd' hx.τ_pos hx.τ_le hx.fine
    hx.b_pos hx.b_le hx.W_pos hx.t_pos hx.t_le hg
  have hj := (switchWindow_bounds (band_pos hm) (band_limit hm)).1
  have hu := (div_le_iff₀ hj).mpr (hi.trans h.transfer)
  exact (add_le_add h.moment hu).trans_eq (by rw [← add_div];norm_num [z])

theorem Choice.impossible (h : Choice L r a d) (f : Front j k J L) :
    Impossible (position (2^d)) (Opposite.sieve (2^d)) := by
  intro T he ho
  have hm := h.box.bulkGe
  have hb := h.rough (downGap f.order f.space)
  have hd := firstWidth h.box
  have hx : rad (position (2^d)) ≤ gap j k J/400 :=
    hd.trans ((width_band hm).trans (by linarith only [hb,band_pos hm]))
  exact Geo.obstruction f he hm (scalePos h.first) (scaleRank h.first).symm.le
    hx hb h.high (h.lowPaid f he ho)

theorem Choice.reached (h : Choice L r a d) (f : Front j k J L) :
    StandardProblem.FixedResult (thresholdAt (position (2^d))) :=
  thresholdResult (positionGe h.box) (downSieve h.box).pos ((upSieve h.box).leOne (by decide))
    (sieveAbove h.box) (h.impossible f)

#print axioms Choice.lowPaid
#print axioms Choice.impossible
#print axioms Choice.reached

end EHReflect.Resolution.Geo
