import EHReflect.CapSplit

/-! Transport each continuous summand to the head on both measures.
The sum of the simplex integrals costs at most the original integral. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit MeasureTheory Filter

variable {β : Type*} {r : Row β Pair} {a c : Pair → Parts}
    {δ b : ℝ} {k i : ℕ} {f : Parts → ℝ}

theorem Mode.ordered (o : Mode) (D : Board) : Ordered (o.row D) o.a o.c := by
  cases o with
  | direct s => exact D.ordered_front s
  | reverse s d => exact D.ordered_switch d s

theorem back_row (hr : Ordered r a c) (hi : i ≤ k) (b : ℝ) (f : Parts → ℝ) :
    r.eval (marked a c b k (f ∘ back i)) = r.eval (marked a c b k f) := by
  let F := fun l t : Parts => ((k+1).factorial:ℝ) * l.prod * f l * square b t
  refine Eq.trans ?_ (hr k i hi F)
  congr 1
  funext w
  unfold marked
  split
  · next hl =>
      have he := back_perm (show i < (a w).length by omega)
      simp only [F,he.prod_eq,Function.comp_apply]
  · rfl

theorem back_simplex (hi : i ≤ k) (hc : Continuous f) :
    (∫ t, (f ∘ back i) t ∂simplex k 1) = ∫ t, f t ∂simplex k 1 := by
  rw [← bring_ok hi 1 zero_le_one le_rfl _ (continuous_STest (hc.comp (back_cont i)) _)]
  apply integral_congr_ae
  filter_upwards [simplex_ae k 1] with t ht
  rw [Function.comp_apply,back_bring (show i < t.length by have := ht.1; omega)]

theorem piece_row (hδ : 0 < δ) (r : Row β Pair) (a c : Pair → Parts) (b : ℝ)
    (k : ℕ) (f : Parts → ℝ) :
    (column a c b δ k r).eval f =
      ∑ i ∈ range (k+1), r.eval (marked a c b k (piece δ k f i)) := by
  rw [column_eval]
  simp only [Row.eval]
  rw [sum_comm (s:=range (k+1))]
  apply sum_congr rfl
  intro z _
  by_cases ht : (a (r.point z)).length = k+1
  · simp only [marked,if_pos ht,← mul_sum,← sum_mul,pieces_total hδ ht]
  · simp only [marked,if_neg ht,mul_zero,sum_const_zero]

theorem piece_int (hδ : 0 < δ) (hc : Continuous f) (hp : ∀ t, 0 ≤ f t) (k : ℕ) :
    (∑ i ∈ range (k+1), ∫ t, piece δ k f i t ∂simplex k 1) ≤ ∫ t, f t ∂simplex k 1 := by
  have hi (i : ℕ) (_ : i ∈ range (k+1)) :
      Integrable (piece δ k f i) (simplex k 1) :=
    (continuous_STest (piece_cont hδ hc k i) _).integrable le_rfl
  rw [← integral_finset_sum _ (f:=piece δ k f) hi]
  refine le_trans (le_of_eq ?_)
    (integral_mono (continuous_STest ((cap_cont δ).mul hc) _ |>.integrable le_rfl)
      ((continuous_STest hc _).integrable le_rfl)
      (fun t => mul_le_of_le_one_left (hp t) (cap_le δ t)))
  apply integral_congr_ae
  filter_upwards [simplex_ae k 1] with t ht
  exact pieces_total hδ ht.1 f

#print axioms piece_row
#print axioms piece_int
end EHReflect.Arithmetic
