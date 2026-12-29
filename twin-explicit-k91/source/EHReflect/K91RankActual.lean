import EHReflect.K91RankParity
import EHReflect.K91RankProd
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology MeasureTheory Short Finset Limit Moments Set
open Lower91

theorem choice_prod_nn91 (s : Bool) (w : Pair) : 0≤(choice s w).prod := by
  cases s
  · exact (pos_product w.1.2).le
  · exact (pos_product w.2.2).le

variable {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
theorem reverse_parityActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    {v : ℝ} (hv : 0<v) (hv' : v≤1) (N : ℕ) (hN : N≤2167) (p : Bool)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
       (parityRank91 (choice s) (choice (!s)) b v N p G)≤
      (∑ n∈range N,if decide ((n+1)%2=1)=p then natInt n v 1 (fun l=>G l*a l) else 0)+eps := by
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  have hB : Basic u (fun i=>(board (S i)).switched d) (choice s) (choice (!s)) :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s hd hd'
  have hF : Family u (samplesGeneric (fun i=>(board (S i)).switched d)
    (choice s) (choice (!s)) coarse b (b+2*d)) (67/b) a := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using ha.1
  have hr : ∀ n<N, 50*(b+2*d)*Four.rankFactor n≤1 := by
    intro n hn
    have hq : Four.rankFactor n≤2167 := by
      rw [Four.rankFactor]
      exact_mod_cast ((Nat.succ_le_of_lt hn).trans hN)
    calc
      _ ≤ 50*(b+2*d)*2167 := mul_le_mul_of_nonneg_left hq (by norm_num [b,d,Resolution.K91.b,Resolution.K91.d])
      _ ≤ 1 := by norm_num [b,d,Resolution.K91.b,Resolution.K91.d]
  exact parityRank_event91 Hybrid91.profile_info hF hB.unit hB.pos (choice_prod_nn91 s)
    (by norm_num [b,Resolution.K91.b]) (by norm_num [b,Resolution.K91.b])
    (by norm_num [b,d,Resolution.K91.b,Resolution.K91.d]) hv hv' N hr p hG hGn heps

theorem fine_parityActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.direct s) fine f (27/2) (3*f) (26*f) a)
    {v : ℝ} (hv : 0<v) (hv' : v≤1) (N : ℕ) (hN : N≤2167) (p : Bool)
    {G : Parts→ℝ} (hG : Continuous G) (hGn : ∀ l,0≤G l)
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).front s).eval
       (parityRank91 first last f v N p G)≤
      (∑ n∈range N,if decide ((n+1)%2=1)=p then natInt n v 1 (fun l=>G l*a l) else 0)+eps := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hF : Family u (samplesGeneric (fun i=>(board (S i)).front s) first last fine f f) ((27/2)/f) a := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using ha.1
  have hr : ∀ n<N, 50*f*Four.rankFactor n≤1 := by
    intro n hn
    have hq : Four.rankFactor n≤2167 := by
      rw [Four.rankFactor]
      exact_mod_cast ((Nat.succ_le_of_lt hn).trans hN)
    calc
      _ ≤ 50*f*2167 := mul_le_mul_of_nonneg_left hq (by norm_num [f,Resolution.K91.f])
      _ ≤ 1 := by norm_num [f,Resolution.K91.f]
  exact parityRank_event91 Quartic91.actual_profile hF hB.unit hB.pos
    (fun w=>(pos_product w.1.2).le) (by norm_num [f,Resolution.K91.f])
    (by norm_num [f,Resolution.K91.f]) (by norm_num [f,Resolution.K91.f]) hv hv' N hr p hG hGn heps

theorem reverse_prodActual91 (hS : Tendsto S u atTop) (s : Bool) {a : Parts→ℝ}
    (ha : Ready u S (.reverse s d) coarse b 67 ((201/100)*b+2*d) (16*(b+2*d)) a)
    (n : ℕ) (hn : n=1∨n=3) {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in (u:Filter ι),((board (S i)).switched d).eval
       (rankProd91 (choice s) (choice (!s)) b n)≤
      integralMom a (ones (n+1)) / (((n+1).factorial:ℝ)*weight (ones (n+1)))+eps := by
  have hd : 0<d := by norm_num [d,Resolution.K91.d]
  have hd' : d≤1/12 := by norm_num [d,Resolution.K91.d]
  have hB : Basic u (fun i=>(board (S i)).switched d) (choice s) (choice (!s)) :=
    Board.switch_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s hd hd'
  have hF : Family u (samplesGeneric (fun i=>(board (S i)).switched d)
    (choice s) (choice (!s)) coarse b (b+2*d)) (67/b) a := by
    simpa [Mode.row,Mode.a,Mode.c,Mode.loss] using ha.1
  have hr : 50*(b+2*d)*Four.rankFactor n≤1 := by
    rcases hn with rfl|rfl <;> norm_num [b,d,Four.rankFactor,Resolution.K91.b,Resolution.K91.d]
  exact rankProd_event91 Hybrid91.profile_info hF hB.unit hB.pos
    (by norm_num [b,Resolution.K91.b]) (by norm_num [b,Resolution.K91.b])
    (by norm_num [b,d,Resolution.K91.b,Resolution.K91.d]) n hr heps
#print axioms reverse_parityActual91
#print axioms fine_parityActual91
#print axioms reverse_prodActual91
end EHReflect.Arithmetic.Frozen91
