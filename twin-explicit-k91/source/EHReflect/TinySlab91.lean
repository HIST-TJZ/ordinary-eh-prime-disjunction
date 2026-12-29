import EHReflect.TinyBandIntegral91
import EHReflect.Frozen91
noncomputable section
namespace EHReflect.Arithmetic.Tiny91
open Finset Limit Filter Topology MeasureTheory Set Moments
open Resolution.K91Hybrid

theorem marked_nn {a c : Pair→Parts} (ha : Facing a c) (F : ℝ→ℝ) (b tau : ℝ)
    (k : ℕ) {g : Parts→ℝ} (hg : ∀ t,0≤g t) (w : Pair) :
    0≤ markedTiny a c F b tau k g w := by
  unfold markedTiny selectRank
  split
  · have hp := (Moments.pos_product (ha w).1).le
    apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hp) (hg _))
    change 0 ≤ (if least (c w)<tau then (Q (rescale b F) (c w))^2 else 0)
    split <;> positivity
  · exact le_rfl

theorem slab_point_le (F : ℝ→ℝ) (b d t tau : ℝ) (hd : 0<d) (w : Pair) :
    (tinySlab d t tau).indicator (coarsePayload F b) w≤ markedTiny first last F b tau 2 (bandSum d) w := by
  by_cases hm : w∈tinySlab d t tau
  · rw [indicator_of_mem hm]
    have hl : (first w).length=3 := hm.1.1
    have hb := bandSum_one_le hd hl hm.1.2
    have ht : least (last w)<tau := hm.2.2
    unfold markedTiny selectRank coarsePayload coarseTest
    simp only [if_pos hl,if_pos ht]
    rw [show (fun x=>F (x/b))=Arithmetic.rescale b F by rfl]
    norm_num [Nat.factorial]
    calc
      _ = 6*(first w).prod*1*(Q (Arithmetic.rescale b F) (last w))^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb
        (mul_nonneg (by norm_num) (prodFirst_nn w))) (sq_nonneg _)
  · rw [indicator_of_not_mem hm]
    exact marked_nn forwardFacing F b tau 2 (bandSum_nn d) w

theorem back_row {β : Type*} {R : Row β Pair} {a c : Pair→Parts}
    (hR : Ordered R a c) {i : ℕ} (hi : i≤2) (F : ℝ→ℝ) (b tau : ℝ) (g : Parts→ℝ) :
    R.eval (markedTiny a c F b tau 2 (g∘back i))=R.eval (markedTiny a c F b tau 2 g) := by
  let G := fun l z : Parts=>((3:ℕ).factorial:ℝ)*l.prod*g l*(if least z<tau then (Q (rescale b F) z)^2 else 0)
  refine Eq.trans ?_ (hR 2 i hi G)
  congr 1
  funext w
  unfold markedTiny selectRank
  split
  · next hl =>
      have he := back_perm (show i<(a w).length by omega)
      simp only [G,he.prod_eq,Function.comp_apply,Nat.reduceAdd]
  · rfl

theorem piece_row {β : Type*} {R : Row β Pair} {a c : Pair→Parts}
    (hR : Holds R (fun w=>99/100≤(a w).sum)) (F : ℝ→ℝ) (b d tau : ℝ) :
    R.eval (markedTiny a c F b tau 2 (bandSum d))=
      ∑ i∈range 3,R.eval (markedTiny a c F b tau 2 (headPiece d i)) := by
  simp only [Row.eval]
  rw [sum_comm (s:=range 3)]
  apply sum_congr rfl
  intro z hz
  by_cases hw : R.w z=0
  · simp [hw]
  by_cases hl : (a (R.point z)).length=3
  · have hs := hR z hz hw
    simp only [markedTiny,selectRank,Nat.reduceAdd,if_pos hl,←mul_sum,←sum_mul,pieces_total hl hs]
  · simp only [markedTiny,selectRank,Nat.reduceAdd,if_neg hl,mul_zero,sum_const_zero]

theorem slab_limit {ι : Type*} {u : Ultrafilter ι} {S : ι→ℕ}
    {F : ℝ→ℝ} {b d t tau δ E ζ : ℝ} (s : Bool)
    (he : EHAt (stride224 δ)) (hδ : 0<δ) (hb : 0<b) (hb' : b≤1)
    (hd : 0<d) (hd' : (201/100)*d≤1) (ht : 0<tau) (ht' : tau<1)
    (hroom : 2*b+tau+δ≤1/200) (hF : GenericShield224.Profile F)
    (hE : DirectMark224.cumulative (deriv (deriv F)) 1≤E)
    (hζ : 0<ζ) (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u,GoodBase (S i))
    {eps : ℝ} (heps : 0<eps) :
    ∀ᶠ i in u,((board (S i)).front s).eval ((tinySlab d t tau).indicator (coarsePayload F b)) ≤
      (tau/b)^2*(price b E ζ*((306/100)*d)+eps) := by
  have hB : Basic u (fun i=>(board (S i)).front s) first last :=
    Board.front_basic (show Tendsto (fun i=>(board (S i)).X) u atTop from hS) s
  have hh : ∀ᶠ i in u,∀ j∈range 3,((board (S i)).front s).eval (markedTiny first last F b tau 2 (headPiece d j∘back j))≤
    (tau/b)^2*(price b E ζ*(∫ t,(headPiece d j∘back j) t ∂simplex 2 1)+eps/3) :=
    (eventually_all_finset _).mpr fun j hj=>marked_limit s he hδ hb hb' ht ht' hroom hF hE hζ hS hX 2
      ((headPiece_cont d j).comp (back_cont j)) (fun t=>headPiece_nn d j _) (headPiece_away d j) (by positivity)
  have hE0 : 0≤E := by
    apply le_trans _ hE
    unfold DirectMark224.cumulative
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _=>sq_nonneg _)
  have hP0 : 0≤price b E ζ := by unfold price;positivity
  filter_upwards [hh,hB.pos,hB.ordered,hB.unit (1/100) (by norm_num)] with i hi hp ho hu
  have hsum : Holds ((board (S i)).front s) (fun w=>99/100≤(first w).sum) := by
    intro j hj hw
    linarith [(abs_le.mp (hu j hj hw)).1]
  refine (Row.mono hp (fun _ _=>slab_point_le F b d t tau hd _)).trans ?_
  rw [piece_row hsum]
  have hj (j : ℕ) (hj : j∈range 3) : j≤2 := Nat.le_of_lt_succ (mem_range.mp hj)
  have hsum' := sum_le_sum (fun j hj'=>by
    have h := hi j hj'
    rw [back_row ho (hj j hj'),back_simplex (hj j hj') (headPiece_cont d j)] at h
    exact h)
  refine hsum'.trans ?_
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul]
  have heq : (3:ℝ)*(eps/3)=eps := by ring
  norm_num only [Nat.cast_ofNat]
  rw [heq]
  simpa only [show (306/100:ℝ)=153/50 by norm_num] using (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (pieces_int hd hd') hP0) eps) (sq_nonneg (tau/b)))

#print axioms slab_point_le
#print axioms slab_limit
end EHReflect.Arithmetic.Tiny91
