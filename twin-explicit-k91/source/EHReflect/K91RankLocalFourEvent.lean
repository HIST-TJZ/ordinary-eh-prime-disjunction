import EHReflect.K91RankLocalEventCore
import EHReflect.K91RankPaidActual
import EHReflect.K91RankPartnerEvent
import EHReflect.K91SignedMain
import EHReflect.K91BroadEnergyActual
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem rankPoly_four_event91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) {a : Parts→ℝ}
    (ha : Ready u S (.reverse false d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {B : ℝ} (hB : 0≤B) (hdef : 2*M u S coarse b-a [1]≤B)
    (hI : 0≤rearDelta91) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval (rankPolyMain91 4 (1578/100))≤Real.sqrt (239*(B+649*(3*rearDelta91)))+eps := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false d
  let A := (B+3*649*rearDelta91)/120960
  let P : ℝ := (101/100)/(89/1625)*(326/10)*(21/2)^3/6
  have ha0 : 0≤A := by dsimp [A];positivity
  have hp0 : 0≤P := by norm_num [P]
  have hC : (1578/100:ℝ)^2*A*P≤239*(B+649*(3*rearDelta91)) := by
    dsimp [A,P];nlinarith only [hB,hI]
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,d,Resolution.K91.d]
  have he' := eh_at_frozen (δ:=e) he (by norm_num [e,f,Resolution.K91.f])
  have hBs : ∀ x,broadHi91<x→broadMixed91 x=0 := fun x hx=>broadMixed_zero91 hx.le
  obtain ⟨D,hD⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 hBs 7
  refine rankPoly_event_aux91 (fun i=>(board (S i)).switched d)
    (Eventually.of_forall fun _=>Board.switch_pos _ (by norm_num [d,Resolution.K91.d]) (by norm_num [d,Resolution.K91.d]))
    4 (by decide) (by norm_num) ha0 hp0 hC ?_ ?_ heps
  · intro eta hη
    exact reverse_prodFourPaidActual91 hS false ha hdef hη
  · intro eta hη
    have H := rankPartner_event91 (o:=o) (r:=4) (w:=89/1625) (s:=broadHi91) (eps:=eta)
      he' ho (by norm_num [e]) hS hX (by decide) (by norm_num) (by norm_num)
      (by norm_num) hD broadMixed_ends91 hBs (show energy497 broadMixed91≤326/10 from broadEnergy1_91)
      (by norm_num [o,Mode.loss,d,Resolution.K91.d,broadHi91,e]) hη
    simpa [o,Mode.a,Mode.c,Mode.row,P] using H
#print axioms rankPoly_four_event91
end EHReflect.Arithmetic.Frozen91
