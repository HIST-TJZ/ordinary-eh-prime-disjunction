import EHReflect.K91FrozenFace
import EHReflect.K91BandAssemble
import EHReflect.FrozenTiny91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments
open Resolution.K91Hybrid

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem band_actual91 (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u:Filter ι),GoodBase (S i)) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a)
    (hr : Realizes u (fun i=>coarseColumn91 ((board (S i)).front s) coarse b) 2 a)
    {L J R : ℝ}
    (hL : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      ((orientedActive d t tau).indicator (marked first last f 2 (fun _=>1)))≤L)
    (hJ : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      ((orientedActive d t tau).indicator (marked first last f 2 List.prod))≤J)
    (hR : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      (fun w=>orientedGate d t tau w*(residualTest coarse b 20 w)^4)≤R) :
    Resolution.ABudget.branchBand91 a d≤
      (3/2)*L+3*(2:ℝ)^59*J+(6/(2:ℝ)^59)*R+
      (Resolution.K91.face:ℝ)+(70/15:ℝ)*5334*d*tau^2/b^3 := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hV := tiny_actual he hS hX s
  have hV' : ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
      ((orientedTiny d t tau).indicator (coarsePayload coarse b))≤
      (70/15:ℝ)*5334*d*tau^2/b^3 := by
    filter_upwards [hV,hB.pos] with i hi hp
    exact (oriented_tiny_le91 hp coarse b d t tau).trans hi
  exact oriented_band_assemble91 hr ha.2.1.basic ha.2.1.symm hB.pos
    (by norm_num [b,Resolution.K91.b]) (by norm_num [d,Resolution.K91.d])
    (by norm_num [d,Resolution.K91.d]) (by norm_num)
    (by norm_num [f,Resolution.K91.f])
    (by norm_num [f,tau,Resolution.K91.f,Resolution.K91.tau])
    (by norm_num [tau,Resolution.K91.tau]) hL hJ hR (face_actual91 hS s ha hr) hV'
#print axioms band_actual91
end EHReflect.Arithmetic.Frozen91
