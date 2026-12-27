import EHReflect.ShortPrice

/-! Use the uniform eventual guard on the exchanged column for the fourth moment. -/
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Short Arithmetic Finset Limit SizedLimit Filter Topology MeasureTheory

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {o : Mode}
    {C b ε : ℝ} {g : Parts → ℝ}

theorem exchanged_head (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hh : Away (b+o.loss) g) (hε : 0 < ε) :
    ∀ᶠ i in u, (o.row (board (S i))).eval (Limit.marked o.c o.a b k g) ≤
      4*C^2/b * (∫ t, g t ∂simplex k 1) + ε := by
  let D := 4*C^2/b
  let η := (ε/2)/D
  have hD : 0 < D := by obtain ⟨_,hv⟩ := hC.exists; have := hv.pos; unfold D; positivity
  have hη : 0 < η := div_pos (half_pos hε) hD
  have hη' : D*η = ε/2 := mul_div_cancel₀ _ hD.ne'
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  obtain ⟨B,hB,hg⟩ := (continuous_STest (hc.comp topUp_cont) k).bd
  let J := headTest b (b+o.loss) η g
  have ht : ∀ᶠ i in u, J.ShortTest o (S i) k {1} (b+o.loss) (B+η) :=
    (hS.eventually window_eventual).mono fun _ hw =>
      head_short ho hb hη hp hB hg hw.log_pos
  have hv : ∀ᶠ i in u, J.value (S i) k {1} ≤
      D * probe (S i) k (fun x => g (topUp x)+η) := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (sized_eventual hb hb'),hS.eventually hC]
      with i hw hz hg'
    exact SizedLimit.head_value hg' hw hz (le_add_of_nonneg_right ho.loss_nonneg) hp hη k
  have hu := ((top_plus_limit_at_level he k hc (hh.face hd) η).comp hS).const_mul D
  have hf := Test.flip_upper_at_level (J:=fun _ => J) (K:=fun _ => {1}) he ho hd hS hX ht hv hu
    (half_pos hε)
  filter_upwards [hf,hS.eventually (flip_head_actual ho hb hη hc hp hh k)] with i hi ha
  apply ha.trans
  apply hi.trans_eq
  rw [mul_add,hη',add_assoc,add_halves]

#print axioms exchanged_head
end EHReflect.Resolution.ShortShift

namespace EHReflect.Resolution.ShortShift
open Short Arithmetic Finset Limit SizedLimit Filter Topology MeasureTheory
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {C b A ε : ℝ} {g : Parts → ℝ}

theorem exchanged_piece (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hε : 0 < ε) {j : ℕ} (hj : j ∈ range (k+1)) :
    ∀ᶠ i in (u : Filter ι), (o.row (board (S i))).eval
      (Limit.marked o.c o.a b k (piece (b+o.loss) k g j)) ≤
      4*C^2/b * (∫ t, piece (b+o.loss) k g j t ∂simplex k 1) + ε := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  have hl := piece_cont hd hc k j
  have hv : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := exchanged_head he ho hC hS hX hb hb' k (hl.comp (back_cont j))
    (fun t => piece_nn hd hp k j (back j t)) (piece_away hd k j g) hε
  filter_upwards [hh] with i hi
  rw [back_row (o.other_order _) hv,back_simplex hv hl] at hi
  exact hi

theorem exchanged_rank (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ∀ᶠ X in atTop, Guard X C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (hA : 4*C^2 ≤ A) :
    UpperRanks u (fun i => o.row (board (S i))) o.c o.a b o.loss A := by
  intro k g hc hp ε hε
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  let η := ε / ((k+1:ℕ):ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hη' : ((k+1:ℕ):ℝ) * η = ε := mul_div_cancel₀ ε (by positivity)
  have hh : ∀ᶠ i in (u : Filter ι), ∀ j ∈ range (k+1),
      (o.row (board (S i))).eval (Limit.marked o.c o.a b k (piece (b+o.loss) k g j)) ≤
      4*C^2/b * (∫ t, piece (b+o.loss) k g j t ∂simplex k 1) + η :=
    (eventually_all_finset _).mpr fun _ hj => exchanged_piece he ho hC hS hX hb hb' k hc hp hη hj
  filter_upwards [hh] with i hi
  unfold samples
  rw [piece_row hd]
  apply le_trans (sum_le_sum hi)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hη']
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (piece_int hd hc hp k) (by positivity : 0 ≤ 4*C^2/b)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hb.le) (integral_nonneg hp))

#print axioms exchanged_piece
#print axioms exchanged_rank
end EHReflect.Resolution.ShortShift
