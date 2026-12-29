import EHReflect.K91OppActualCap
import EHReflect.K91OppRawActual
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set

theorem opponent_actual91 {u : Ultrafilter ℕ} {S : ℕ→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hbad : ∀ i, Bad (S i)) :
    ∀ᶠ i in (u:Filter ℕ),((board (S i)).switched d).eval oppSwitchAbs91<1/16 := by
  have hX : ∀ᶠ i in (u:Filter ℕ),GoodBase (S i) := Eventually.of_forall fun i=>(hbad i).1
  have eh := eh_at_frozen (δ:=1/100) he (by norm_num [f,Resolution.K91.f])
  have hm := oppRaw_event91 (d:=d) (rho:=rho91) (δ:=1/100)
    (by norm_num [d,Resolution.K91.d]) (by norm_num [d,Resolution.K91.d])
    (by norm_num [rho91,Resolution.K91.rho]) (by norm_num [rho91,Resolution.K91.rho])
    (by norm_num) (by norm_num [d,rho91,Resolution.K91.d,Resolution.K91.rho]) eh hS hX
  exact opp_actual_cap91 he hS hbad hm
#print axioms opponent_actual91
end EHReflect.Arithmetic.Frozen91
