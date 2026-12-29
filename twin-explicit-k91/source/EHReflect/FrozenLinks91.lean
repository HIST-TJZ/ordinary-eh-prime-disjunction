import EHReflect.Frozen91
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Finset Limit Moments MeasureTheory Filter Topology
open Lower91
open Resolution.K91Hybrid

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
variable (he : EHAt (2^91)) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
include he hS hX

theorem coarse_linked (s : Bool) :
    ∃ a e,
      Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a ∧
      Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) e ∧
      Realizes u (fun i=>coarseColumn91 ((board (S i)).front s) coarse b) 2 a ∧
      e [1]*switchWindow d=switchMoment a d := by
  obtain ⟨a,ha⟩ := coarse_direct he hS hX s
  obtain ⟨e,he'⟩ := coarse_reverse he hS hX s
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  have hb : 0<b := by norm_num [b,Resolution.K91.b]
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hE : Basic u (fun i=>(board (S i)).switched d) (choice s) (choice (!s)) :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s hd hd'
  have hFa : Family u (samplesGeneric (fun i=>(board (S i)).front s) first last coarse b b) (67/b) a := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using ha.1
  have hFe : Family u (samplesGeneric (fun i=>(board (S i)).switched d) (choice s) (choice (!s)) coarse b (b+2*d)) (67/b) e := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using he'.1
  have hr := exact_coarse_rank3 hFa hB.unit hb (by norm_num [b,Resolution.K91.b,Four.rankFactor])
  have hl : ∀ᶠ i in (u : Filter ι),linkedGeneric ((board (S i)).front s) ((board (S i)).switched d) (choice s) (choice (!s)) coarse b d :=
    Eventually.of_forall fun i=>exact_link (board (S i)) s coarse b hd hd'
  have heng := link hFa hFe hB.unit hE.unit hB.pos hb
    (by norm_num [b,Resolution.K91.b,Four.rankFactor]) hd hd'
    (by norm_num [b,d,Resolution.K91.b,Resolution.K91.d])
    (by norm_num [b,d,Resolution.K91.b,Resolution.K91.d,Four.rankFactor]) hl
  exact ⟨a,e,ha,he',hr,heng⟩

theorem fine_bad (s : Bool) (hBad : ∀ᶠ i in (u : Filter ι),Bad (S i)) :
    ∃ a,Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a ∧ a [1]=0 := by
  obtain ⟨a,ha⟩ := fine_direct he hS hX s
  have hn : ∀ᶠ i in (u : Filter ι),Holds ((.direct s : Mode).row (board (S i)))
      (fun w=>((.direct s : Mode).a w).length≠1) :=
    hBad.mono fun i hi=>Board.absent (D:=board (S i)) hi s
  exact ⟨a,ha,noFirst ha.1 hn⟩

theorem coarse_bad_linked (s : Bool) (hBad : ∀ᶠ i in (u : Filter ι),Bad (S i)) :
    ∃ a e,
      Ready u S (.direct s) coarse b 67 ((201/100)*b) (18*b) a ∧
      Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) e ∧
      Realizes u (fun i=>coarseColumn91 ((board (S i)).front s) coarse b) 2 a ∧
      e [1]*switchWindow d=switchMoment a d ∧ a [1]=0 := by
  obtain ⟨a,e,ha,he',hr,hl⟩ := coarse_linked he hS hX s
  have hn : ∀ᶠ i in (u : Filter ι),Holds ((.direct s : Mode).row (board (S i)))
      (fun w=>((.direct s : Mode).a w).length≠1) :=
    hBad.mono fun i hi=>Board.absent (D:=board (S i)) hi s
  exact ⟨a,e,ha,he',hr,hl,noFirst ha.1 hn⟩

#print axioms coarse_linked
#print axioms fine_bad
#print axioms coarse_bad_linked
end EHReflect.Arithmetic.Frozen91
