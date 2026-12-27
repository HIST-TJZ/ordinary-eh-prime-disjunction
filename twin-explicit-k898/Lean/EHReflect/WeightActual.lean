import EHReflect.WeightConflict

/-! Use the sharp guard on all tested ranks, at the unique ordinary level. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Tilt Path Opposite Geo StandardProblem Mirror SizedLimit

variable {m p t u w G q L r a l j k J : ℕ}

theorem inflate {e : ℕ} (h : 64*p+2 ≤ e) : 2*posIndex p+2 ≤ 2^e := by
  have hp : 1 ≤ (2:ℕ)^(64*p) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [posIndex]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) h)
  rw [pow_add]
  omega

theorem actual (h : Parameters m p t u w G q L r a l) (f : Sharp.Plan j k J L)
    (he : EHAt (level (posIndex p))) :
    ∀ᶠ N : ℕ in atTop, ¬ Bad N := by
  by_contra hx
  have hh : ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ Bad N := by
    intro M
    by_contra! hm
    exact hx (eventually_atTop.mpr ⟨M,hm⟩)
  choose S hS bad using hh
  have htop : Tendsto S anchor atTop :=
    (tendsto_atTop_mono hS tendsto_id).mono_left (Ultrafilter.of_le _)
  have hX : ∀ᶠ i in (anchor : Filter ℕ), GoodBase (S i) := Eventually.of_forall fun i => (bad i).1

  have hn := indexGe h.budget.fine
  have h₀ := from_boards explicitCosts hn he htop bad
  have h₁ := otherFromBoards explicitCosts hn he htop hX (sieveLo u).pos
    ((sieveHi u).leOne (by omega)) h.budget.sieveWidth
  have hm := pairGe h.budget.bulk
  have hρ := downGap f.order f.space
  have hb := roughBand hρ h.rough
  have hd := h.budget.coarseWidth
  have hx : rad (posIndex p) ≤ gap j k J/400 :=
    hd.trans ((width_band hm).trans (by linarith only [hb,band_pos hm]))
  have hu : gap j k J/400 ≤ edge j k/2 := by linarith only [gap_le j k J,hρ.pos]
  have hv := hu.trans (half_le_self (edge_pos j k).le)
  have hh := supported hn he (hx.trans hv)
  have hz := signed j k f.spacing hh htop hX (band_pos hm) (band_limit hm) (hb.trans hv)
  have hr := h₀.rear false _ (at_step hm)
  have hs := genuineTail j k J hh htop hX (band_pos hm) (band_limit hm) (hb.trans hu) hr.pos hr.unit
  have ht := Sharp.pairEstimate j k hh htop hX (at_step hm) (hb.trans hv) J
  have hv' := Sharp.projection hn he htop hX h₀ (at_step hm) (gap_range j k J).2.le hx hb
  have hrank (s : Bool) := Sharp.switchedRanks hn he htop hX hm s
    (b:=gap j k J/400) (by have := hρ.pos;positivity) hx
    (by linarith only [hb,(gap_range j k J).2])
  refine h.conflict f h₀ h₁ hrank hz ?_ hv'
  filter_upwards [hs,ht] with i hi hi'
  exact hi.trans ((add_le_add_right (hi'.trans f.boundary) _).trans (by norm_num))

theorem reached (h : Parameters m p t u w G q L r a l) (f : Sharp.Plan j k J L) :
    FixedResult (thresholdAt (posIndex p)) := by
  let n := posIndex p
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := Weighted.actual h f ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩


theorem sufficient {e : ℕ} (h : Parameters m p t u w G q L r a l) (f : Sharp.Plan j k J L)
    (he : 64*p+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (Weighted.inflate he) (Weighted.reached h f)

#print axioms inflate
#print axioms actual
#print axioms reached
#print axioms sufficient


end EHReflect.Resolution.Weighted
