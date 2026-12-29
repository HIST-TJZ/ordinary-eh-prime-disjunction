import EHReflect.K91FaceExactFee
import EHReflect.FrozenLinks91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments
open Resolution.K91Hybrid

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem face_actual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a)
    (hr : Realizes u (fun i=>coarseColumn91 ((board (S i)).front s) coarse b) 2 a) :
    ∀ ε>0,∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
       ((orientedFace d (Resolution.K91.t:ℝ)).indicator (coarsePayload coarse b))
        ≤(Resolution.K91.face:ℝ)+ε := by
  intro ε hε
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hb : 0<b := by norm_num [b,Resolution.K91.b]
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hC : 0≤67/b := by positivity
  have hbound : ∀ᵐ l ∂simplex 2 1,a l≤67/b :=
    Eventually.of_forall fun l=>(ha.1.bounds l).2
  have h := face_eventual91 (t:=(Resolution.K91.t:ℝ)) (ε:=ε) hr ha.1.tests hC hbound hB.pos hB.unit hd
    (by norm_num [d,Resolution.K91.d]) (by norm_num [Resolution.K91.t])
    (by norm_num [d,Resolution.K91.d,Resolution.K91.t]) hε
  have hfee : (Resolution.K91.face:ℝ)=3*(67/b)*(Resolution.K91.t:ℝ)/(1-2*d) := by
    norm_num [b,d,Resolution.K91.face,Resolution.K91.A,Resolution.K91.b,Resolution.K91.d,Resolution.K91.t]
  exact h.mono fun i hi => (by simpa only [hfee] using hi)
#print axioms face_actual91
end EHReflect.Arithmetic.Frozen91
