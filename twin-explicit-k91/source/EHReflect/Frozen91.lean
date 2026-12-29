import EHReflect.LowerSeams91
import EHReflect.LowerCompletion91
import EHReflect.HybridProfileEnergy91
import EHReflect.QuarticActual91
import EHReflect.K91NumericBase
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Moments MeasureTheory Filter Topology
open Lower91

abbrev b : ℝ := (Resolution.K91.b:ℝ)
abbrev d : ℝ := (Resolution.K91.d:ℝ)
abbrev f : ℝ := (Resolution.K91.f:ℝ)
abbrev coarse : ℝ→ℝ := Hybrid91.profile
abbrev fine : ℝ→ℝ := Resolution.Even224.profile
abbrev M {ι : Type*} (u : Ultrafilter ι) (S : ι→ℕ) (F : ℝ→ℝ) (q : ℝ) :=
  GenericShield224.common u S F q

def Ready {ι : Type*} (u : Ultrafilter ι) (S : ι→ℕ) (o : Mode)
    (F : ℝ→ℝ) (q A h H : ℝ) (a : Parts→ℝ) : Prop :=
  Family u (samplesGeneric (fun i=>o.row (board (S i))) o.a o.c F q (q+o.loss)) (A/q) a ∧
  Completion a (M u S F q) q o.loss A ∧
  Almost (fun t=>H<firstVal t →
    |quad (M u S F q) a t|≤A*h/q ∧ |cubic (M u S F q) a t|≤A*h^2/q)

theorem actual_ready {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {q δ D h H : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D) (hδ : 0<δ) (hδ' : δ≤q+o.loss)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    (hq : 0<q) (hq' : q≤1) (hs' : (49/100)*(q+o.loss)≤1)
    (hh : 0<h) (hspan : 2*q+o.loss+δ≤h)
    (h2L : Wide291.L*h≤1) (h3L : Wide391.L*h≤1)
    (hH : 16*(q+o.loss)≤H) (hroom : (856/100)*h≤H)
    (hcut : h≤cutoff q o.loss) (hH' : H<100*cutoff q o.loss)
    (hB : Basic u (fun i=>o.row (board (S i))) o.a o.c) (hFace : Facing o.a o.c) :
    ∃ a,Ready u S o F q (10*D) h H a := by
  obtain ⟨a,ha⟩ := actual_family he ho hF hD hFD hδ hδ' hS hX hq hq' hs' hB hFace
  have h2R : D*DirectMark224.rate (Wide291.w h) Wide291.lam0 (Wide291.lam1 h) ((398/100)/h) ((382/10)/h^3)<10*D/h := by
    rw [Wide291.rate_scaling hh,← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hh
    nlinarith
  have h3R : D*DirectMark224.rate (Wide391.w h) Wide391.lam0 (Wide391.lam1 h) ((398/100)/h) ((382/10)/h^3)<10*D/h := by
    rw [Wide391.rate_scaling hh,← mul_div_assoc]
    apply div_lt_div_of_pos_right _ hh
    nlinarith
  have ham := sharp_moments he ho hF hD hFD hδ hq hq' hh hspan h2L h3L h2R h3R hH hroom hS hX ha hB.unit
  exact ⟨a,ha,old_completion ho hq hD hF hq' hFD hS hh hcut hH' ha ham,ham⟩

theorem eh_at_frozen {δ : ℝ} (he : EHAt (2^91)) (hd : f≤δ) : EHAt (stride224 δ) := by
  apply supported224 (n:=2^91-3) (by decide) (by decide) he
  have hf : fine224 (2^91-3)=f := by norm_num [b,d,f,fine224,Resolution.K91.f]
  rw [hf]
  exact hd

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
variable (he : EHAt (2^91)) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
include he hS hX

theorem coarse_direct (s : Bool) :
    ∃ a,Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have eh := eh_at_frozen (δ:=b/100) he (by norm_num [b,d,f,Resolution.K91.b,Resolution.K91.f])
  have hF : energy497 coarse < 67/10 := Hybrid91.profile_energy1.trans_lt (by norm_num)
  have hr := actual_ready (o:=.direct s) (q:=b) (δ:=b/100) (D:=67/10)
    (h:=(201/100)*b) (H:=18*b) eh trivial Hybrid91.profile_info (by norm_num) hF
    (by norm_num [b,d,f,Resolution.K91.b]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.b])
    hS hX
    (by norm_num [b,d,f,Resolution.K91.b]) (by norm_num [b,d,f,Resolution.K91.b])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.b])
    (by norm_num [b,d,f,Resolution.K91.b]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.b])
    (by norm_num [b,d,f,Wide291.L,Wide291.c,Wide291.a,Wide291.ell,Resolution.K91.b])
    (by norm_num [b,d,f,Wide391.L,Wide391.c,Wide391.a,Wide391.ell,Resolution.K91.b])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.b]) (by norm_num [b,d,f,Resolution.K91.b])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.b])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.b]) hB forwardFacing
  simpa only [show (10*(67/10):ℝ)=67 by norm_num] using hr

theorem coarse_reverse (s : Bool) :
    ∃ a,Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a := by
  have hd : 0<d := by norm_num [b,d,f,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [b,d,f,Resolution.K91.d]
  have hB : Basic u (fun i=>(board (S i)).switched d) (choice s) (choice (!s)) :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s hd hd'
  have hFace : Facing (choice s) (choice (!s)) := by
    cases s
    · exact forwardFacing
    · exact reverseFacing
  have eh := eh_at_frozen (δ:=b/100) he (by norm_num [b,d,f,Resolution.K91.b,Resolution.K91.f])
  have hF : energy497 coarse < 67/10 := Hybrid91.profile_energy1.trans_lt (by norm_num)
  have hr := actual_ready (o:=.reverse s d) (q:=b) (δ:=b/100) (D:=67/10)
    (h:=(201/100)*b+2*d) (H:=16*(b+2*d)) eh ⟨hd,hd'⟩ Hybrid91.profile_info (by norm_num) hF
    (by norm_num [b,d,f,Resolution.K91.b]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.b,Resolution.K91.d])
    hS hX
    (by norm_num [b,d,f,Resolution.K91.b]) (by norm_num [b,d,f,Resolution.K91.b])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,Resolution.K91.b,Resolution.K91.d]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,Wide291.L,Wide291.c,Wide291.a,Wide291.ell,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,Wide391.L,Wide391.c,Wide391.a,Wide391.ell,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.b,Resolution.K91.d]) (by norm_num [b,d,f,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.b,Resolution.K91.d]) hB hFace
  simpa only [show (10*(67/10):ℝ)=67 by norm_num] using hr

theorem fine_direct (s : Bool) :
    ∃ a,Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have eh := eh_at_frozen (δ:=f) he le_rfl
  have hF : energy497 fine < 27/20 := Resolution.EvenEnergy224.energy_bound1.trans_lt (by norm_num)
  have hr := actual_ready (o:=.direct s) (q:=f) (δ:=f) (D:=27/20) (h:=3*f) (H:=26*f)
    eh trivial Quartic91.actual_profile (by norm_num) hF
    (by norm_num [b,d,f,Resolution.K91.f]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.f])
    hS hX
    (by norm_num [b,d,f,Resolution.K91.f]) (by norm_num [b,d,f,Resolution.K91.f])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.f])
    (by norm_num [b,d,f,Resolution.K91.f]) (by norm_num [b,d,f,Mode.loss,Resolution.K91.f])
    (by norm_num [b,d,f,Wide291.L,Wide291.c,Wide291.a,Wide291.ell,Resolution.K91.f])
    (by norm_num [b,d,f,Wide391.L,Wide391.c,Wide391.a,Wide391.ell,Resolution.K91.f])
    (by norm_num [b,d,f,Mode.loss,Resolution.K91.f]) (by norm_num [b,d,f,Resolution.K91.f])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.f])
    (by norm_num [b,d,f,cutoff,Mode.loss,Resolution.K91.f]) hB forwardFacing
  simpa only [show (10*(27/20):ℝ)=27/2 by norm_num] using hr

#print axioms actual_ready
#print axioms coarse_direct
#print axioms coarse_reverse
#print axioms fine_direct
end EHReflect.Arithmetic.Frozen91
