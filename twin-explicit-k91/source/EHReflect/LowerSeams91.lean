import EHReflect.LowerCore91
import EHReflect.K91BandColumn
import EHReflect.HybridColumnDef91
import EHReflect.BoardRows

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Short Finset Limit Filter Topology MeasureTheory Set
open Resolution.K91Hybrid

theorem actual_family {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ} {o : Mode}
    {F : ℝ→ℝ} {b δ D : ℝ}
    (he : EHAt (stride224 δ)) (ho : o.Allowed) (hF : GenericShield224.Profile F)
    (hD : 0<D) (hFD : energy497 F<D) (hδ : 0<δ) (hδ' : δ≤b+o.loss)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι),GoodBase (S i))
    (hb : 0<b) (hb' : b≤1) (hs' : (49/100)*(b+o.loss)≤1)
    (hB : Basic u (fun i=>o.row (board (S i))) o.a o.c) (hFace : Facing o.a o.c) :
    ∃ a,Family u (samplesGeneric (fun i=>o.row (board (S i))) o.a o.c F b (b+o.loss)) (10*D/b) a := by
  apply familyGeneric hB hFace (by positivity)
  intro n
  exact generic_column_limited he ho hF hD hFD hδ hδ' hS hX hb hb' hs' n

theorem coarse_column_eval {β : Type*} (R : Row β Pair) (F : ℝ→ℝ) (b : ℝ) (f : Parts→ℝ) :
    (coarseColumn91 R F b).eval f=R.eval (markedGeneric first last F b 2 f) := by
  apply sum_congr rfl
  intro j _
  simp only [coarseColumn91,coarsePayload,coarseTest,markedGeneric,selectRank]
  rw [show (fun x=>F (x/b))=Arithmetic.rescale b F by rfl]
  split <;> norm_num [Nat.factorial] <;> ring

theorem exact_coarse_rank3 {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
    {F : ℝ→ℝ} {b δ C : ℝ} {a : Parts→ℝ}
    (h : Family u (samplesGeneric R first last F b δ) C a)
    (hs : unitRows u R first) (hδ : 0<δ) (hsmall : 50*δ*Four.rankFactor 2≤1) :
    Realizes u (fun i=>coarseColumn91 (R i) F b) 2 a := by
  intro g hg
  apply (exact_rank h hs hδ hsmall hg).congr'
  exact Eventually.of_forall fun i=>(coarse_column_eval (R i) F b g).symm

#print axioms actual_family
#print axioms exact_coarse_rank3
end EHReflect.Arithmetic.Lower91

noncomputable section
namespace EHReflect.Arithmetic.Lower91
open Finset Limit Filter Topology Set MeasureTheory Moments Four

def linkedGeneric {β γ : Type*} (R : Row γ Pair) (S : Row β Pair) (a c : Pair→Parts)
    (F : ℝ→ℝ) (b d : ℝ) :=
  S.eval (markedGeneric a c F b 0 (fun _=>1))*switchWindow d=
    R.eval (markedGeneric first last F b 1 (payment d))

theorem exact_link (D : Board) (s : Bool) (F : ℝ→ℝ) (b : ℝ) {d : ℝ}
    (hd : 0<d) (hd' : d≤1/12) :
    linkedGeneric (D.front s) (D.switched d) (choice s) (choice (!s)) F b d := by
  unfold linkedGeneric Row.eval
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  have hJ := (switchWindow_bounds hd hd').1.ne'
  simp only [markedGeneric,selectRank,Board.switch_choice,Board.front_first,Board.front_last,
    Nat.zero_add,Nat.reduceAdd,Nat.factorial_one,Nat.factorial_two,Nat.cast_one,Nat.cast_ofNat]
  change D.switchPay d z * _ * _ = D.frontPay s z * _
  unfold Board.switchPay Board.frontPay
  by_cases hB : (D.B z).length=2 <;> by_cases hY : (D.Y s z).length=1 <;>
    simp only [hB,hY,if_pos,if_neg,if_false,if_true,zero_mul,mul_zero,mul_one,one_mul]
  field_simp
  ring

variable {ι β γ : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair} {S : ι→Row γ Pair}
    {a c : Pair→Parts} {d e : Parts→ℝ} {b δ C D r : ℝ} {F : ℝ→ℝ}

theorem column_full {n : ℕ} {i : ι} (ha : Holds (R i) (fun p=>|(a p).sum-1|≤1/2))
    (hb : 0<δ) (hd : 50*δ*rankFactor n≤1) (f : Parts→ℝ) :
    (samplesGeneric R a c F b δ n i).eval f=(R i).eval (markedGeneric a c F b n f) := by
  unfold samplesGeneric
  rw [column_evalGeneric]
  apply sum_congr rfl
  intro j hj
  by_cases hw : (R i).w j=0
  · rw [hw,zero_mul,zero_mul]
  have hsum : 1/2≤(a ((R i).point j)).sum := by linarith [(abs_le.mp (ha j hj hw)).1]
  unfold markedGeneric selectRank
  split
  · next hl => simp only [cap_full hb hd hl hsum,one_mul]
  · rfl

theorem atom (h : Family u (samplesGeneric R a c F b δ) C d)
    (hs : unitRows u R a) (hδ : 0<δ) (hd : 50*δ*rankFactor 0≤1) :
    Tendsto (fun i=>(R i).eval (markedGeneric a c F b 0 (fun _=>1))) u (𝓝 (d [1])) := by
  have he := exact_rank h hs hδ hd (g:=fun _=>1) continuous_const
  simpa only [dual,simplex_atom zero_lt_one,integral_dirac,mul_one] using he

theorem noFirst (h : Family u (samplesGeneric R a c F b δ) C d)
    (hn : ∀ᶠ i in (u : Filter ι),Holds (R i) (fun w=>(a w).length≠1)) : d [1]=0 := by
  have he := h.realizes 0 (fun _=>1) continuous_const
  simp only [simplex_atom zero_lt_one,integral_dirac,mul_one] at he
  apply tendsto_nhds_unique he
  apply tendsto_const_nhds.congr'
  filter_upwards [hn] with i hi
  unfold samplesGeneric
  rw [column_evalGeneric]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  by_cases hw : (R i).w j=0
  · rw [hw,zero_mul]
  simp [markedGeneric,selectRank,hi j hj hw]

theorem window (h : Family u (samplesGeneric S first last F b b) C d)
    (hs : unitRows u S first) (hp : ∀ᶠ i in (u : Filter ι),(S i).Pos)
    (hb : 0<b) (hd : 50*b*rankFactor 1≤1) (hr : 0<r) (hr' : r≤1/12) :
    Tendsto (fun i=>(S i).eval (markedGeneric first last F b 1 (payment r))) u
      (𝓝 (switchMoment d r)) := by
  have hp' : ∀ᶠ i in (u : Filter ι),(samplesGeneric S first last F b b 1 i).Pos :=
    hp.mono fun _ hi=>column_pos hi forwardFacing F b b 1
  apply ((h.realizes 1).window (h.tests _) hp' hr hr').congr'
  exact (hs (1/2) (by norm_num)).mono fun _ hi=>column_full hi hb hd _

theorem link (h : Family u (samplesGeneric S first last F b b) C d)
    (he : Family u (samplesGeneric R a c F b δ) D e)
    (hs : unitRows u S first) (ht : unitRows u R a) (hp : ∀ᶠ i in (u : Filter ι),(S i).Pos)
    (hb : 0<b) (hd : 50*b*rankFactor 1≤1) (hr : 0<r) (hr' : r≤1/12)
    (hδ : 0<δ) (he0 : 50*δ*rankFactor 0≤1)
    (hl : ∀ᶠ i in (u : Filter ι),linkedGeneric (S i) (R i) a c F b r) :
    e [1]*switchWindow r=switchMoment d r :=
  tendsto_nhds_unique (((atom he ht hδ he0).mul_const _).congr' hl)
    (window h hs hp hb hd hr hr')

#print axioms exact_link
#print axioms link
end EHReflect.Arithmetic.Lower91
