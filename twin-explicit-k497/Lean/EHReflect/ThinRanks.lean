import EHReflect.ThinMean
import EHReflect.ShortConclusion

/-! Every projected rank and every continuous nonnegative test on the conditioned row. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Short Finset Arithmetic Limit SizedLimit Filter Topology MeasureTheory

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {n : ℕ} {d : ℝ} {C b A ε : ℝ} {g : Parts → ℝ}

theorem thin_piece (he : EHAt (stride b)) (s : Bool) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hn : n ≤ 8191) (hx : Four.dy n ≤ d) (hy : d ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hε : 0 < ε) {j : ℕ} (hj : j ∈ range (k+1)) :
    ∀ᶠ i in (u : Filter ι), (scopedRow d ((board (S i)).front s)).eval
      (Limit.marked last first b k (piece b k g j)) ≤
      (toll*(4*C^2))/b * (∫ t, piece b k g j t ∂simplex k 1) + ε := by
  have hd := hb
  have hl := piece_cont hd hc k j
  have hv : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := thin_head he s hC hS hX hb hb' k (hl.comp (back_cont j))
    (fun t => piece_nn hd hp k j (back j t)) (piece_away hd k j g) hε hn hx hy
  filter_upwards [hh] with i hi
  rw [back_row (scoped_order (Board.ordered_other _ s) d) hv,back_simplex hv hl] at hi
  exact hi

theorem thin_rank (he : EHAt (stride b)) (s : Bool) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hn : n ≤ 8191) (hx : Four.dy n ≤ d) (hy : d ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hA : (toll*(4*C^2)) ≤ A) :
    UpperRanks u (fun i => scopedRow d ((board (S i)).front s)) last first b 0 A := by
  intro k g hc hp ε hε
  have hd := hb
  let η := ε / ((k+1:ℕ):ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hη' : ((k+1:ℕ):ℝ) * η = ε := mul_div_cancel₀ ε (by positivity)
  have hh : ∀ᶠ i in (u : Filter ι), ∀ j ∈ range (k+1),
      (scopedRow d ((board (S i)).front s)).eval (Limit.marked last first b k (piece b k g j)) ≤
      (toll*(4*C^2))/b * (∫ t, piece b k g j t ∂simplex k 1) + η :=
    (eventually_all_finset _).mpr fun _ hj => thin_piece he s hC hS hX hn hx hy hb hb' k hc hp hη hj
  filter_upwards [hh] with i hi
  unfold samples
  rw [add_zero]
  rw [piece_row hd]
  apply le_trans (sum_le_sum hi)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hη']
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (piece_int hd hc hp k) (div_nonneg (mul_nonneg toll_pos.le (mul_nonneg (by norm_num) (sq_nonneg C))) hb.le)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hb.le) (integral_nonneg hp))

#print axioms thin_piece
#print axioms thin_rank
end EHReflect.Resolution.Thin
