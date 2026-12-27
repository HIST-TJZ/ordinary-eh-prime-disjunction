import EHReflect.MarkIncome

/-! Retain the marked coefficient all the way through the finite sum of rectangles. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four SizedLimit

variable {X : ℕ} {o : Mode} {B D D₁ D₂ C w v r : ℝ} {F G : ℝ → ℝ}

structure Costs (X : ℕ) (r B D₁ : ℝ) (F : ℝ → ℝ) where
  cost : ℝ
  smooth : SmoothCost 7 cost F
  low : SmoothCost 1 D₁ F
  high : ℝ
  second : SmoothCost 2 high F
  price : r*high ≤ D₁
  limit : 132*cost ≤ Real.log (pre X)
  error : B^2*Test.totalError r 0 X ≤ 1

theorem pairBound (h : PairRoom o X r) (hC : Guard X C)
    (hf : ShortProfile B 1 w F) (hg : ShortProfile D 1 v G)
    (hf' : Costs X r B D₁ F) (hg' : Costs X r D D₂ G)
    (hp : 2*w+3*r ≤ 1-o.loss-r) (hq : 2*v+3*r ≤ 1-o.loss-r) (i j : ℕ) :
    o.count (board X) (majorant X r F G i j) ≤ unitCost D₁ C r + unitCost D₂ C r := by
  have he : majorant X r F G i j = fun Y Z =>
      (dy j)^2 * halfBand X r F i j true Y Z +
      (dy i)^2 * halfBand X r G j i false Y Z := rfl
  rw [he,Mode.count_add,Mode.count_mul,Mode.count_mul]
  exact add_le_add (Marked.income h hC hf hf'.smooth hf'.low hf'.second hf'.price hf'.limit hf'.error hp i j true) (Marked.income h hC hg hg'.smooth hg'.low hg'.second hg'.price hg'.limit hg'.error hq j i false)

theorem total (h : PairRoom o X r) (hC : Guard X C)
    (hf : ShortProfile B 1 w F) (hg : ShortProfile D 1 v G)
    (hf' : Costs X r B D₁ F) (hg' : Costs X r D D₂ G)
    (hp : 2*w+3*r ≤ 1-o.loss-r) (hq : 2*v+3*r ≤ 1-o.loss-r) (J : ℕ) :
    o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      8 * dy J * (unitCost D₁ C r + unitCost D₂ C r) := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let A := fun z : ℕ × ℕ => fun Y Z =>
    dy z.1 * dy z.2 * majorant X r F G z.1 z.2 Y Z
  have ht : o.count (board X) (pairTail X (bandTop r J/4) F G) ≤
      o.count (board X) (fun Y Z => ∑ z ∈ fringe J N, A z Y Z) :=
    h.stage.allowed.count_mono fun _ _ hY hZ =>
      onFringe h.bands hn hY.residual hZ.residual F G J
  rw [Mode.count_sum] at ht
  apply ht.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (fringe_le J N)
    (add_nonneg (unitNonneg D₁ hC h.bands.pos) (unitNonneg D₂ hC h.bands.pos)))
  rw [sum_mul]
  apply sum_le_sum
  intro z _
  unfold A
  rw [Mode.count_mul]
  exact mul_le_mul_of_nonneg_left (pairBound h hC hf hg hf' hg' hp hq _ _)
    (mul_nonneg (dy_pos _).le (dy_pos _).le)

#print axioms pairBound
#print axioms total


end EHReflect.Resolution.Marked
