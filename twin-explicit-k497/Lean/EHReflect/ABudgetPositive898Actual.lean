import EHReflect.RadiusRetain
import EHReflect.RadiusBoundary25
import EHReflect.RadiusGuardWide
import EHReflect.ABudgetOppSplitLimit
import EHReflect.ABudgetPositive898Both
import EHReflect.ABudgetNatInterface

/-! For every selected guard, check the actual support radius and invoke the proved projection on the same reflected rows. -/
noncomputable section
open EHReflect.Resolution.ABudgetNat (Together RetainGateWide)
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace EHReflect.Resolution.ABudgetPositive898
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff
open Alternate Radius

open ABudgetRate15 (prices fixed_boards otherRows)
open Leibniz Weighted Tower Tilt Path Opposite Geo StandardProblem Mirror SizedLimit Separate


structure CompactPlan (j k J L : ℕ) : Prop where
  spacing : j=k+2
  positive : 0<J
  boundary : 8*Four.dy J*Localize.compactCost25 (edge j k) 13 ≤1/8
  space : j+2*J+9≤L

theorem CompactPlan.order {j k J L : ℕ} (h : CompactPlan j k J L) : k≤j := by
  have := h.spacing
  omega

variable {L j k J A H Q s : ℕ}

theorem actual (hrough : 2*band 16 ≤ Four.dy L/400) (hsamples : 10 ≤ L)
    (hgate : RetainGateWide.{0} 9 16 46 35 9 L j k J) (f : CompactPlan j k J L) (g : ABudgetOppSplit.Budget 14 L s H Q) (hcapacity : L+1≤A) (hlimit : A+6≤64*14)
    (hpay : 6+20+64*14+8+5*(L+A+4)+5≤2^s)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192)
    (he : EHAt (level (posIndex 14))) :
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

  have hn := indexGe (by decide : 1 ≤ 14)
  have h₀ := from_boards explicitCosts hn he htop bad
  have h₀' := fixed_boards hn he htop bad
  have h₁ := otherRows hn he htop hX (sieveLo 520).pos
    ((sieveHi 520).leOne (by omega)) sieve520
  have hm : 2 ≤ 16 := by decide
  have hρ := downGap f.order f.space
  have hb : 2*band 16 ≤ gap j k J/400 :=
    hrough.trans (div_le_div_of_nonneg_right ((upDy L).le hρ le_rfl) (by norm_num))
  have hd := coarse9
  have hx : rad (posIndex 14) ≤ gap j k J/400 :=
    hd.trans (relative9.trans (by linarith only [hb,band_pos hm]))
  have hu : gap j k J/400 ≤ edge j k/2 := by linarith only [gap_le j k J,hρ.pos]
  have hv := hu.trans (half_le_self (edge_pos j k).le)
  have hh := supported hn he (hx.trans hv)
  have hz := signed j k f.spacing hh htop hX (band_pos hm) (band_limit hm) (hb.trans hv)
  have hr := h₀.rear false _ (at_step hm)
  have hs := genuineTail j k J hh htop hX (band_pos hm) (band_limit hm) (hb.trans hu) hr.pos hr.unit
  have ht := Localize.pairEstimate_compact25 j k hh htop hX (at_step hm) (hb.trans hv) f.positive (by norm_num : (0:ℝ)<13)
  have hv' := Sharp.projection hn he htop hX h₀ (at_step hm) (gap_range j k J).2.le hx hb
  have hrank (s : Bool) := Sharp.switchedRanks hn he htop hX hm s
    (b:=gap j k J/400) (by have := hρ.pos;positivity) hx
    (by linarith only [hb,(gap_range j k J).2])
  have hg (s : Bool) (i : ℕ) (hi : i ∈ range (L+1)) :
      UpperRanks anchor ((reflectTables anchor S).switched 16) (choice s) (choice (!s))
        (guardWide i) (2*band 16) Sharp.allowance := by
    have h₁ := hrough.trans
      (guardWide_lower hsamples (Nat.lt_succ_iff.mp (mem_range.mp hi)))
    exact Sharp.switchedRanks hn he htop hX hm s (guardWide_pos i)
      (hd.trans (relative9.trans (by linarith only [h₁,band_pos hm])))
      (by linarith only [h₁,guardWide_le i])
  have hh' := both9 he htop hX h₀' h₁
  obtain ⟨c,hc⟩ := ABudgetFlip.from_front (by decide : 1 ≤ 14) he htop bad (by decide : 1 ≤ 14) (indexWidth 14).le
  have hsym : ∀ᶠ i in (anchor : Filter ℕ),
      (((reflectTables anchor S).switched 16 i)).eval (Mirror.small j k J) ≤ 3/16 := by
    filter_upwards [hs,ht] with i hi hi'
    exact hi.trans ((add_le_add_right (hi'.trans f.boundary) _).trans (by norm_num))
  have hnum : Evidence anchor numericRates (rad (posIndex 14)) (reflectTables anchor S) := by
    rw [numeric_eq]
    exact h₀
  have hret := hgate (p:=14) (v:=anchor) (T:=reflectTables anchor S) hnum hh' hleft hright f.order hρ hrank hg hz hsym
  exact ABudgetOppSplit.upper g hcapacity hlimit hpay hc htop hρ (gap_range j k J).2 (band_pos hm) (band_limit hm)
    ((indexWidth 14).ge.trans (hd.trans relative9)) (hv' false) hret

theorem reached (hrough : 2*band 16 ≤ Four.dy L/400) (hsamples : 10 ≤ L)
    (hgate : RetainGateWide.{0} 9 16 46 35 9 L j k J) (f : CompactPlan j k J L) (g : ABudgetOppSplit.Budget 14 L s H Q) (hcapacity : L+1≤A) (hlimit : A+6≤64*14)
    (hpay : 6+20+64*14+8+5*(L+A+4)+5≤2^s)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192) :
    FixedResult (thresholdAt (posIndex 14)) := by
  let n := posIndex 14
  obtain ⟨hp,hq⟩ := thresholdAt_bounds n
  refine ⟨hp,hq,?_⟩
  intro θ hl hu he
  have ha := thresholdAt_level n hl (he.elim id ((Psi.level_iff hu).mpr))
  have hx := ABudgetPositive898.actual hrough hsamples hgate f g hcapacity hlimit hpay hleft hright ha
  refine ⟨?_,disjunction_of_eventually_not_bad hx⟩
  obtain ⟨M,hM⟩ := eventually_atTop.mp hx
  refine ⟨M,?_⟩
  intro N hn hd
  by_contra hh
  exact hM N hn ⟨hd,fun n h hp => hh ⟨n,h.1,h.2,hp⟩⟩


theorem sufficient {e : ℕ} (hrough : 2*band 16 ≤ Four.dy L/400) (hsamples : 10 ≤ L)
    (hgate : RetainGateWide.{0} 9 16 46 35 9 L j k J) (f : CompactPlan j k J L) (g : ABudgetOppSplit.Budget 14 L s H Q) (hcapacity : L+1≤A) (hlimit : A+6≤64*14)
    (hpay : 6+20+64*14+8+5*(L+A+4)+5≤2^s)
    (hleft : Bend (sym j) 8192) (hright : Bend (Four.approximant k) 8192)
    (he : 64*14+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (Weighted.inflate he) (ABudgetPositive898.reached hrough hsamples hgate f g hcapacity hlimit hpay hleft hright)

#print axioms actual
#print axioms reached
#print axioms sufficient


end EHReflect.Resolution.ABudgetPositive898
