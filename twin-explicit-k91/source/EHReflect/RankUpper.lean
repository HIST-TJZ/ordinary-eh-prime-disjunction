import EHReflect.PieceSum

/-! Ordinary EH implies the rank bound, uniformly in the rank and
in the two orientations, after the prescribed sequential limits. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory

variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {C b A ε : ℝ} {g : Parts → ℝ}

theorem piece_limit (he : OrdinaryEH) (ho : o.Allowed) (hC : ShieldBound C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hε : 0 < ε) {j : ℕ} (hj : j ∈ range (k+1)) :
    ∀ᶠ i in (u : Filter ι), (o.row (board (S i))).eval
      (marked o.a o.c b k (piece (b+o.loss) k g j)) ≤
      4*C^2/b * (∫ t, piece (b+o.loss) k g j t ∂simplex k 1) + ε := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  have hl := piece_cont hd hc k j
  have hv : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := head_limit he ho hC hS hX hb hb' k (hl.comp (back_cont j))
    (fun t => piece_nn hd hp k j (back j t)) (piece_away hd k j g) hε
  filter_upwards [hh] with i hi
  rw [back_row (o.ordered _) hv,back_simplex hv hl] at hi
  exact hi

theorem rank_upper (he : OrdinaryEH) (ho : o.Allowed) (hC : ShieldBound C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (hA : 4*C^2 ≤ A) :
    UpperRanks u (fun i => o.row (board (S i))) o.a o.c b o.loss A := by
  intro k g hc hp ε hε
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  let η := ε / ((k+1:ℕ):ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hη' : ((k+1:ℕ):ℝ) * η = ε := mul_div_cancel₀ ε (by positivity)
  have hh : ∀ᶠ i in (u : Filter ι), ∀ j ∈ range (k+1),
      (o.row (board (S i))).eval (marked o.a o.c b k (piece (b+o.loss) k g j)) ≤
      4*C^2/b * (∫ t, piece (b+o.loss) k g j t ∂simplex k 1) + η :=
    (eventually_all_finset _).mpr fun _ hj => piece_limit he ho hC hS hX hb hb' k hc hp hη hj
  filter_upwards [hh] with i hi
  unfold samples
  rw [piece_row hd]
  apply le_trans (sum_le_sum hi)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hη']
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (piece_int hd hc hp k) (by positivity : 0 ≤ 4*C^2/b)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hb.le) (integral_nonneg hp))

#print axioms rank_upper
end EHReflect.Arithmetic
