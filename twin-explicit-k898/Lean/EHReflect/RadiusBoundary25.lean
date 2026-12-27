import EHReflect.RadiusBoundaryIncome25
import EHReflect.RadiusBoundaryHalf

/-! Each orientation uses the same ordinary level and the same reciprocal multiplier. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X n m J : ℕ} {o : Mode} {r u : ℝ}

def compactCost25 (r u : ℝ) := (u*38800 + u⁻¹ * compactUnit25 r)/2

theorem side_compact25 (hu : 0 < u) (h : PairRoom o X r) (hC : Guard X (101/50))
    (hn : 5*r ≤ Four.width n) (hm : 5*r ≤ Four.width m) (hf : Bills X r n) (hg : Bills X r m)
    (hl : 2 ≤ Four.width n*Real.log X) (hl' : 2≤Four.width m*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (hq : 2*(1/2-Four.width m/2)+3*r ≤ 1-o.loss-r) (i j : ℕ) (s : Bool) :
    o.count (board X) (arm X r u (approximant n) (approximant m) i j s) ≤ 2*compactCost25 r u := by
  have hi := income_compact25 h hC hn hf hl hp i j s
  have hj := markedIncome_compact25 h hC hm hg hl' hq j i (!s)
  unfold arm
  rw [Mode.count_add]
  simp only [Mode.count_mul]
  exact (add_le_add (mul_le_mul_of_nonneg_left hi hu.le)
    (mul_le_mul_of_nonneg_left hj (inv_nonneg.mpr hu.le))).trans_eq (by unfold compactCost25;ring)

theorem total_compact25 (hu : 0 < u) (h : PairRoom o X r) (hC : Guard X (101/50))
    (hn : 5*r ≤ Four.width n) (hm : 5*r ≤ Four.width m) (hf : Bills X r n) (hg : Bills X r m)
    (hl : 2 ≤ Four.width n*Real.log X) (hl' : 2 ≤ Four.width m*Real.log X)
    (hp : 2*(1/2-Four.width n/2)+3*r ≤ 1-o.loss-r)
    (hq : 2*(1/2-Four.width m/2)+3*r ≤ 1-o.loss-r) (hJ : 0 < J) :
    o.count (board X) (pairTail X (bandTop r J/4) (approximant n) (approximant m)) ≤
      8 * dy J * compactCost25 r u := by
  obtain ⟨N,hn'⟩ := h.bands.cover
  let F := approximant n
  let G := approximant m
  let A := fun z : ℕ × ℕ => fun Y Z =>
    dy z.1 * dy z.2 * (major X r u F G z.1 z.2 Y Z/2)
  have ht : o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      o.count (board X) (fun Y Z => ∑ z ∈ fringe J N, A z Y Z) :=
    h.stage.allowed.count_mono fun _ _ hY hZ =>
      onFringeHalf hu h.bands hn' hY.residual hZ.residual F G hJ
  rw [Mode.count_sum] at ht
  apply ht.trans
  have hc : 0 ≤ compactCost25 r u := by unfold compactCost25 compactUnit25;have := h.bands.pos;positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_le J N) hc)
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  unfold A
  rw [Mode.count_mul]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (dy_pos _).le (dy_pos _).le)
  rw [show (fun Y Z => major X r u F G z.1 z.2 Y Z/2) = (fun Y Z => (1/2:ℝ)*major X r u F G z.1 z.2 Y Z) by funext;ring,Mode.count_mul]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<2)
  rw [← mul_assoc,show (2:ℝ)*(1/2)=1 by norm_num,one_mul]
  unfold major
  by_cases he : z.1 = 0
  · simp only [if_pos he]
    exact side_compact25 hu h hC hm hn hg hf hl' hl hq hp _ _ _
  · simp only [if_neg he]
    exact side_compact25 hu h hC hn hm hf hg hl hl' hp hq _ _ _


open Path
variable {v : Ultrafilter ℕ} {S : ℕ → ℕ} {c : ℝ}
theorem pairEstimate_compact25 (j k : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S v atTop) (hX : ∀ᶠ i in (v : Filter ℕ), GoodBase (S i))
    {m : ℕ} (hm : Step m) (hu : 2*band m ≤ edge j k) {J : ℕ} (hJ : 0 < J) (hc' : 0 < c) :
    ∀ᶠ i in (v : Filter ℕ), ((board (S i)).switched (band m)).eval (absPair j k J)
      ≤ 8*Four.dy J*compactCost25 (edge j k) c := by
  let o := Mode.reverse false (band m)
  have hd := band_pos hm.1
  have hd' := band_limit hm.1
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss = 2*band m := rfl
  have hp : 2*(1/2-Four.width j/2)+3*edge j k ≤ 1-o.loss-edge j k := by
    linarith only [hl,edge_first j k,hu]
  have hq : 2*(1/2-Four.width k/2)+3*edge j k ≤ 1-o.loss-edge j k := by
    linarith only [hl,edge_last j k,hu]
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho
    (edge_pos j k) (edge_lt j k)), hS.eventually Sharp.guardEventually,
    hS.eventually (Sharp.prepared he j (edge_first j k)), hS.eventually (Sharp.prepared he k (edge_last j k)), hS.eventually (room j),
    hS.eventually (room k)] with i hi hs hc hf hg hl₁ hl₂
  unfold absPair
  rw [tail_exact hd hd']
  exact total_compact25 hc' (hs hi) hc (edge_first j k) (edge_last j k) hf.some hg.some hl₁ hl₂ hp hq hJ



theorem compact_boundary25 :
    8*Four.dy 25*compactCost25 (edge 2 0) 13 ≤ 1/8 := by
  norm_num [compactCost25,compactUnit25,edge,Four.width,Four.dy]

#print axioms side_compact25
#print axioms total_compact25
#print axioms pairEstimate_compact25
#print axioms compact_boundary25
end EHReflect.Resolution.Localize
