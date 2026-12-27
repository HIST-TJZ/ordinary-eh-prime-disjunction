import EHReflect.OppositePrices

/-! Opposite estimates are supplied by the same EH assertion on genuine boards. No second distribution hypothesis is used. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

open StandardProblem
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}
    {n j k J L r i d : ℕ} {b : ℝ}

def Impossible (n : ℕ) (b : ℝ) : Prop :=
  ∀ (T : Tables Arithmetic.Label), Evidence anchor numericRates (rad n) T →
    Other anchor T numericRates b → False

theorem fromGenuine (hn : 64 ≤ n) (he : EHAt (level n))
    (hb : 0 < b) (hb' : b ≤ 1) (hd : rad n ≤ b)
    (h : Impossible n b) : ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hx
  have hh : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hx (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS bad using hh
  have htop : Tendsto S anchor atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  have hX : ∀ᶠ i in (anchor : Filter ℕ), GoodBase (S i) := Eventually.of_forall fun i => (bad i).1
  exact h _ (from_boards explicitCosts hn he htop bad)
    (otherFromBoards explicitCosts hn he htop hX hb hb' hd)

theorem thresholdResult (hn : 64 ≤ n)
    (hb : 0 < b) (hb' : b ≤ 1) (hd : rad n ≤ b)
    (h : Impossible n b) : FixedResult (thresholdAt n) := by
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := fromGenuine hn ha hb hb' hd h
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩

theorem refutation (h : Size L r i d) (f : Front j k J L) :
    Impossible (position (2^d)) (sieve (2^d)) := by
  intro T he ho
  have hp := h.box
  have hm := budget hp
  have hb := h.rough (downGap f.order f.space)
  have hd := firstWidth hp
  have hx : rad (position (2^d)) ≤ gap j k J/400 :=
    hd.trans ((Path.width_band hm.m_ge).trans
      (by linarith only [hb,Path.band_pos hm.m_ge]))
  exact Tilt.obstruction f he hm.m_ge (h.window f) hx hb h.high
    (lowPaid hm (h.window f) hb he ho hd (lastWidth _).le)

theorem reached (h : Size L r i d) (f : Front j k J L) :
    FixedResult (thresholdAt (position (2^d))) :=
  thresholdResult (positionGe h.box) (downSieve h.box).pos ((upSieve h.box).leOne (by decide))
    (sieveAbove h.box) (refutation h f)

#print axioms fromGenuine
#print axioms thresholdResult
#print axioms refutation
#print axioms reached

end EHReflect.Resolution.Opposite
