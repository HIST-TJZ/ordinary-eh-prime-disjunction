import EHReflect.RadiusRetain

/-! For every selected guard, check the actual support radius and invoke the proved projection on the same reflected rows. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Alternate

open ShortShift (prices budgetMax faceMax oddMax fixed_boards otherRows)
open Leibniz Weighted Tower Tilt Path Opposite Geo StandardProblem Mirror SizedLimit Separate

variable {m z I p u w G q L r a j k J A H Q : ℕ}

theorem actual (d : Margin.Account m z I p u w G q a)
    (h : Mesh m z I G q L r a j) (f : Alternate.Plan j k J L) (g : Alternate.Budget p L A H Q)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192)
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

  have hn := indexGe d.base.fine
  have h₀ := from_boards explicitCosts hn he htop bad
  have h₀' := fixed_boards hn he htop bad
  have h₁ := otherRows hn he htop hX (sieveLo u).pos
    ((sieveHi u).leOne (by omega)) d.base.sieveWidth
  have hm := pairGe h.window
  have hρ := downGap f.order f.space
  have hb := roughBand hρ h.rough
  have hd := d.base.coarseWidth
  have hx : rad (posIndex p) ≤ gap j k J/400 :=
    hd.trans (d.base.relative.trans (by linarith only [hb,band_pos hm]))
  have hu : gap j k J/400 ≤ edge j k/2 := by linarith only [gap_le j k J,hρ.pos]
  have hv := hu.trans (half_le_self (edge_pos j k).le)
  have hh := supported hn he (hx.trans hv)
  have hz := signed j k f.spacing hh htop hX (band_pos hm) (band_limit hm) (hb.trans hv)
  have hr := h₀.rear false _ (at_step hm)
  have hs := genuineTail j k J hh htop hX (band_pos hm) (band_limit hm) (hb.trans hu) hr.pos hr.unit
  have ht := Localize.pairEstimate j k hh htop hX (at_step hm) (hb.trans hv) f.positive (Localize.pay_pos j)
  have hv' := Sharp.projection hn he htop hX h₀ (at_step hm) (gap_range j k J).2.le hx hb
  have hrank (s : Bool) := Sharp.switchedRanks hn he htop hX hm s
    (b:=gap j k J/400) (by have := hρ.pos;positivity) hx
    (by linarith only [hb,(gap_range j k J).2])
  have hg (s : Bool) (i : ℕ) (hi : i ∈ range (L+1)) :
      UpperRanks anchor ((reflectTables anchor S).switched (2^z)) (choice s) (choice (!s))
        (guard i) (2*band (2^z)) Sharp.allowance := by
    have h₁ := (roughBand (downDy L) h.rough).trans
      (guard_lower h.samples (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    exact Sharp.switchedRanks hn he htop hX hm s (guard_pos i)
      (hd.trans (d.base.relative.trans (by linarith only [h₁,band_pos hm])))
      (by linarith only [h₁,guard_le i])
  have hh' := d.both he htop hX h₀' h₁
  obtain ⟨c,hc⟩ := from_front d.base.fine he htop bad d.base.fine (indexWidth p).le
  have hsym : ∀ᶠ i in (anchor : Filter ℕ),
      (((reflectTables anchor S).switched (2^z) i)).eval (Mirror.small j k J) ≤ 3/16 := by
    filter_upwards [hs,ht] with i hi hi'
    exact hi.trans ((add_le_add_right (hi'.trans f.boundary) _).trans (by norm_num))
  have hret := Radius.retain h h₀ hh' hleft hright f.order hρ hrank hg hz hsym
  exact Alternate.upper g hc htop hρ (gap_range j k J).2 (band_pos hm) (band_limit hm)
    ((indexWidth p).ge.trans (hd.trans (liftWidth h.ratio h.window))) (hv' false) hret

theorem reached (d : Margin.Account m z I p u w G q a)
    (h : Mesh m z I G q L r a j) (f : Alternate.Plan j k J L) (g : Alternate.Budget p L A H Q)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192) :
    FixedResult (thresholdAt (posIndex p)) := by
  let n := posIndex p
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := Radius.actual d h f g hleft hright ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩


theorem sufficient {e : ℕ} (d : Margin.Account m z I p u w G q a)
    (h : Mesh m z I G q L r a j) (f : Alternate.Plan j k J L) (g : Alternate.Budget p L A H Q)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192)
    (he : 64*p+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (Weighted.inflate he) (Radius.reached d h f g hleft hright)

#print axioms actual
#print axioms reached
#print axioms sufficient


end EHReflect.Resolution.Radius
