import EHReflect.K91ColumnNumbers
import EHReflect.K91SmallColumnEvent
import EHReflect.K91NumericBase
import EHReflect.K91BroadEnergyActual
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open scoped ContDiff
open DirectMark224

private abbrev dLocal91 : ℝ := (Resolution.K91.d:ℝ)
private abbrev fLocal91 : ℝ := (Resolution.K91.f:ℝ)
private theorem eh_at_local91 {δ : ℝ} (he : EHAt (2^91)) (hd : fLocal91≤δ) : EHAt (stride224 δ) := by
  apply supported224 (n:=2^91-3) (by decide) (by decide) he
  have hf : fine224 (2^91-3)=fLocal91 := by norm_num [fLocal91,fine224,Resolution.K91.f]
  rw [hf]
  exact hd
private theorem broadEndsLocal91 : Ends broadMixed91 := fun x hx=>
  broadMixed_zero91 (by norm_num [broadHi91]; linarith)

theorem compact_smallB_mode_event91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) :
    ∀ᶠ i in (u:Filter ι),((Mode.reverse false dLocal91).row (Arithmetic.board (S i))).eval
      (fun w=>primeSmallAbs91 localRho91 broadMixed91 ((Mode.reverse false dLocal91).a w) ((Mode.reverse false dLocal91).c w))≤54314/1000 := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false dLocal91
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,dLocal91,Resolution.K91.d]
  have he' := eh_at_local91 (δ:=e) he (by norm_num [e,fLocal91,Resolution.K91.f])
  have hBs : ∀ x,broadHi91<x→broadMixed91 x=0 := fun x hx=>broadMixed_zero91 hx.le
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 hBs 7
  have H := primeSmallAbs_event91 (u:=(u:Filter ι)) (S:=S) (δ:=e) (G:=broadMixed91) (B:=B) (r:=broadHi91) (E1:=326/10) (E2:=142000) (o:=o) (eps:=1/10^5) he' ho (by norm_num [e]) hS hX
    (w:=localW091) (rho:=localRho91) (l1:=374959/1000)
    (by norm_num [localW091]) (by norm_num [localW091]) (by norm_num [localRho91])
    (by norm_num [localRho91,broadHi91]) (by norm_num [localRho91]) (by norm_num [broadHi91])
    (by norm_num) hB broadEndsLocal91 hBs
    (show energy497 broadMixed91≤326/10 from broadEnergy1_91)
    (show cumulative (deriv (deriv broadMixed91)) 1≤142000 from broadEnergy2_91)
    (by norm_num [localW091,localRho91,broadHi91,e,o,Mode.loss,dLocal91,Resolution.K91.d]) (by norm_num)
  have hp : (101/100)/localW091*((142000/(2*(374959/1000))+(101/100)*(374959/1000)/2)*(2*Real.sqrt localRho91))+1/10^5≤54314/1000 :=
    (add_le_add_right rateSmallB_bound91 (1/10^5)).trans (by norm_num)
  exact H.mono (fun i hi=>hi.trans hp)
#print axioms compact_smallB_mode_event91


end EHReflect.Arithmetic.Frozen91
