import EHReflect.K91BoundaryNumbers
import EHReflect.K91CompactFixed
import EHReflect.K91BoundaryYEvent
import EHReflect.K91RowDecompose
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open DirectMark224

theorem boundaryX_fixed91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    (r : ℕ) (hr : r=2∨r=4) :
    ∀ᶠ i in (u:Filter ι),((Arithmetic.board (S i)).switched d).eval
      (polyBoundaryX91 r (boundGamma91 r))≤ (if r=2 then 335/10000 else 46435/100000) := by
  let e : ℝ := 1/10^6
  let o := Mode.reverse false d
  have ho : o.Allowed := by norm_num [o,Mode.Allowed,d,Resolution.K91.d]
  have he' := eh_at_frozen (δ:=e) he (by norm_num [e,f,Resolution.K91.f])
  have hBs : ∀ x,broadHi91<x→broadMixed91 x=0 := fun x hx=>broadMixed_zero91 hx.le
  obtain ⟨B,hB⟩ := Four.smooth_cost (b:=broadHi91) broadMixed_smooth91 hBs 7
  have H := boundaryX_event91 (o:=o) (r:=r) (w:=boundWidthX91 r) (rho:=rhoX91)
    (R:=broadHi91) (v:=cutB91) (l0:=576805/10^6) (l1:=374959/1000) (E1:=326/10) (E2:=142000) (eps:=1/10^7)
    he' ho (by norm_num [e]) hS hX (by rcases hr with rfl|rfl <;> decide)
    (by rcases hr with rfl|rfl <;> norm_num [boundWidthX91])
    (by rcases hr with rfl|rfl <;> norm_num [boundWidthX91])
    (by rcases hr with rfl|rfl <;> norm_num [boundWidthX91])
    (by norm_num [rhoX91]) (by rcases hr with rfl|rfl <;> norm_num [rhoX91])
    (by rcases hr with rfl|rfl <;> norm_num [rhoX91])
    hB broadMixed_ends91 hBs (show energy497 broadMixed91≤326/10 from broadEnergy1_91)
    (show cumulative (deriv (deriv broadMixed91)) 1≤142000 from broadEnergy2_91)
    (by norm_num [broadHi91]) (by norm_num [cutB91]) (by norm_num [cutB91,broadHi91])
    (by norm_num [cutB91]) (by norm_num) (by norm_num)
    (by rcases hr with rfl|rfl <;> norm_num [boundWidthX91,cutB91,broadHi91,e,o,Mode.loss,d,Resolution.K91.d]) (by norm_num)
  filter_upwards [H] with i hi
  have hg : 0≤boundGamma91 r := by rcases hr with rfl|rfl <;> norm_num [boundGamma91]
  have H := mul_le_mul_of_nonneg_left hi hg
  rw [show polyBoundaryX91 r (boundGamma91 r) =
    boundGamma91 r • (fun w=>rankBoundary91 r (1/2^15) true broadMixed91 (first w) (last w)) from rfl,Row.smul]
  exact H.trans (boundaryPriceX91 r hr rateB_bound91)

#print axioms boundaryX_fixed91
end EHReflect.Arithmetic.Frozen91
