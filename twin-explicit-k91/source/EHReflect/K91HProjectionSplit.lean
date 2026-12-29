import EHReflect.K91HProjectionCore
import EHReflect.SharpOpen
import EHReflect.OneLevel
import EHReflect.BoardScale
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Resolution
set_option maxHeartbeats 600000

theorem h_projection91 {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i))
    {F F' : ℝ→ℝ} (hF : ProfileTest F) (hc : Continuous F)
    (hdF : ∀ x,HasDerivAt F (F' x) x) (hc' : Continuous F') {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched hD91).eval (hRaw91 F)≤(17/hWidth91)*energy 1 F'+eps := by
  have hd : 0<hD91 := by norm_num [hD91]
  have hd' : hD91≤1/12 := by norm_num [hD91]
  have hB : Basic u (fun i=>(board (S i)).switched hD91) last first :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) true hd hd'
  have hB0 : Basic u (fun i=>(board (S i)).switched hD91) first last :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) false hd hd'
  have hb : 0<hWidth91 := by norm_num [hWidth91,hRho91]
  have hb' : hWidth91≤1 := by norm_num [hWidth91,hRho91]
  have hep : EHAt (level (2^90-1)) := by simpa [show level (2^90-1)=2^91 by decide] using he
  have eh := supported (by decide : 64≤(2^90-1)) hep
    (show Path.rad (2^90-1)≤hWidth91+2*hD91 from by norm_num [Path.rad,hWidth91,hRho91,hD91])
  have hup : UpperRanks u (fun i=>(board (S i)).switched hD91) last first hWidth91 (2*hD91) 17 :=
    SizedLimit.rank_upper_at_level (o:=.reverse true hD91) eh ⟨hd,hd'⟩ Sharp.guardEventually hS hX hb hb' Sharp.priced
  exact h_projection_core91 hup hB.pos hB.unit hB0.unit hF hc hdF hc' heps
#print axioms h_projection91
end EHReflect.Arithmetic.Frozen91
