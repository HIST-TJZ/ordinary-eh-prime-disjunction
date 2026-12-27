import EHReflect.BalancePaid

/-! Keep the same marked test, the same ranks and the same positivity margin at the smaller fine index. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Tilt Path Opposite Geo StandardProblem Mirror SizedLimit

variable {L r a d j k J : ℕ}

theorem positionEq (d : ℕ) : position (2^d) = 2^(d*1024) := by
  rw [position,fineIndex,← pow_mul,← pow_mul]

theorem inflatePosition {d e : ℕ} (h : d*1024+2 ≤ e) :
    2*position (2^d)+2 ≤ 2^e := by
  have hp : 1 ≤ (2:ℕ)^(d*1024) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [positionEq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) h)
  rw [pow_add]
  omega

theorem actual (h : Good L r a d) (f : Marked.Plan j k J L)
    (he : EHAt (level (Balance.position (2^d)))) :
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

  have hn := Balance.positionGe h.box
  have h₀ := from_boards explicitCosts hn he htop bad
  have h₁ := otherFromBoards explicitCosts hn he htop hX (Balance.downSieve h.box).pos
    ((Balance.upCutoff h.box).leOne (by decide)) (Balance.cutoffAbove h.box)
  have hm := h.box.bulkGe
  have hρ := downGap f.order f.space
  have hb := h.rough hρ
  have hd := Balance.firstWidth h.box
  have hx : rad (Balance.position (2^d)) ≤ gap j k J/400 :=
    hd.trans ((width_band hm).trans (by linarith only [hb,band_pos hm]))
  have hu : gap j k J/400 ≤ edge j k/2 := by linarith only [gap_le j k J,hρ.pos]
  have hv := hu.trans (half_le_self (edge_pos j k).le)
  have hh := supported hn he (hx.trans hv)
  have hz := signed j k f.spacing hh htop hX (band_pos hm) (band_limit hm) (hb.trans hv)
  have hr := h₀.rear false _ (at_step hm)
  have hs := genuineTail j k J hh htop hX (band_pos hm) (band_limit hm) (hb.trans hu) hr.pos hr.unit
  have ht := Marked.pairEstimate j k hh htop hX (at_step hm) (hb.trans hv) J
  have hv' := projection hn he htop hX h₀ (at_step hm) (gap_range j k J).2.le hx hb
  refine Fifth.conflict hρ h₀ hm (scalePos h.first) (scaleRank h.first).symm.le
    hx hb h.high (Balance.lowPaid h hρ h₀ h₁) hz ?_ f.second hv'
  filter_upwards [hs,ht] with i hi hi'
  exact hi.trans ((add_le_add_right (hi'.trans f.boundary) _).trans (by norm_num))

theorem reached (h : Good L r a d) (f : Marked.Plan j k J L) :
    FixedResult (thresholdAt (Balance.position (2^d))) := by
  let n := Balance.position (2^d)
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := Balance.actual h f ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩


theorem sufficient {e : ℕ} (h : Good L r a d) (f : Marked.Plan j k J L)
    (he : d*1024+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (Balance.inflatePosition he) (Balance.reached h f)

#print axioms actual
#print axioms reached
#print axioms sufficient


end EHReflect.Resolution.Balance
