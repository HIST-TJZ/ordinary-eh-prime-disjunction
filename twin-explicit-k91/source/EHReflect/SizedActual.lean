import EHReflect.SizedTailCost
import EHReflect.SizedPrice
import EHReflect.SizedOpen
import EHReflect.SizedRetain

/-! A genuine family of counterexamples would yield the signed test and all shifted tails from the same single level. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Opposite Speed Geo StandardProblem Mirror

variable {L r a d j k J : ℕ}

structure Plan (j k J L : ℕ) : Prop where
  spacing : j = k+2
  second : Four.charge (200*allowance) gainPrice 1 k ≤ 1/8
  boundary : 8*Four.dy J*tailCost j k ≤ 1/8
  space : j+2*J+9 ≤ L

theorem Plan.order (h : Plan j k J L) : k ≤ j := by have := h.spacing;omega

theorem actual (h : Params L r a d) (f : Plan j k J L)
    (he : EHAt (level (Speed.position (2^d)))) :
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

  have hn := Speed.positionGe h.box
  have h₀ := from_boards explicitCosts hn he htop bad
  have h₁ := otherFromBoards explicitCosts hn he htop hX (downSieve h.box).pos
    ((upSieve h.box).leOne (by decide)) (Speed.sieveAbove h.box)
  have hm := h.box.bulkGe
  have hρ := downGap f.order f.space
  have hb := h.rough hρ
  have hd := Speed.firstWidth h.box
  have hx : rad (Speed.position (2^d)) ≤ gap j k J/400 :=
    hd.trans ((width_band hm).trans (by linarith only [hb,band_pos hm]))
  have hu : gap j k J/400 ≤ edge j k/2 := by linarith only [gap_le j k J,hρ.pos]
  have hv := hu.trans (half_le_self (edge_pos j k).le)
  have hh := supported hn he (hx.trans hv)
  have hz := signed j k f.spacing hh htop hX (band_pos hm) (band_limit hm) (hb.trans hv)
  have hr := h₀.rear false _ (at_step hm)
  have hs := genuineTail j k J hh htop hX (band_pos hm) (band_limit hm) (hb.trans hu) hr.pos hr.unit
  have ht := pairEstimate j k hh htop hX (at_step hm) (hb.trans hv) J
  have hv' := projection hn he htop hX h₀ (at_step hm) (gap_range j k J).2.le hx hb
  refine conflict hρ h₀ hm (scalePos h.first) (scaleRank h.first).symm.le
    hx hb h.high (Mirror.lowPaid h hρ h₀ h₁) hz ?_ f.second hv'
  filter_upwards [hs,ht] with i hi hi'
  exact hi.trans ((add_le_add_right (hi'.trans f.boundary) _).trans (by norm_num))

theorem reached (h : Params L r a d) (f : Plan j k J L) :
    FixedResult (thresholdAt (Speed.position (2^d))) := by
  let n := Speed.position (2^d)
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := actual h f ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩


theorem sufficient {e : ℕ} (h : Params L r a d) (f : Plan j k J L)
    (he : d*11264+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (Speed.inflatePosition he) (reached h f)

#print axioms actual
#print axioms reached
#print axioms sufficient

end EHReflect.Resolution.SizedLimit
