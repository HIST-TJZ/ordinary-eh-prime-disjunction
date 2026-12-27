import EHReflect.OneEstimate

/-! One level for a fixed tested width and a fixed pair of half profiles. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology MeasureTheory
variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {o : Mode}
    {C b ε : ℝ} {g : Parts → ℝ}

theorem head_limit_at_level (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ShieldBound C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in u, GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hh : Away (b+o.loss) g) (hε : 0 < ε) :
    ∀ᶠ i in u, (o.row (board (S i))).eval (marked o.a o.c b k g) ≤
      4*C^2/b * (∫ t, g t ∂simplex k 1) + ε := by
  let D := 4*C^2/b
  let η := (ε/2)/D
  have hD : 0 < D := by have := hC.pos; unfold D; positivity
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
    filter_upwards [hS.eventually window_eventual,hS.eventually (sized_eventual hb hb')]
      with i hw hz
    exact head_value hC hw hz (le_add_of_nonneg_right ho.loss_nonneg) hp hη k
  have hu := ((top_plus_limit_at_level he k hc (hh.face hd) η).comp hS).const_mul D
  have hf := Test.observe_upper_at_level (J:=fun _ => J) (K:=fun _ => {1}) he ho hd hS hX ht hv hu
    (half_pos hε)
  filter_upwards [hf,hS.eventually (head_actual ho hb hη hc hp hh k)] with i hi ha
  apply ha.trans
  apply hi.trans_eq
  rw [mul_add,hη',add_assoc,add_halves]

#print axioms head_limit_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology MeasureTheory
variable {ι : Type*} {u : Ultrafilter ι} {S : ι → ℕ}
    {o : Mode} {C b A ε : ℝ} {g : Parts → ℝ}

theorem piece_limit_at_level (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ShieldBound C)
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hb : 0 < b) (hb' : b ≤ 1) (k : ℕ) (hc : Continuous g)
    (hp : ∀ t, 0 ≤ g t) (hε : 0 < ε) {j : ℕ} (hj : j ∈ range (k+1)) :
    ∀ᶠ i in (u : Filter ι), (o.row (board (S i))).eval
      (marked o.a o.c b k (piece (b+o.loss) k g j)) ≤
      4*C^2/b * (∫ t, piece (b+o.loss) k g j t ∂simplex k 1) + ε := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  have hl := piece_cont hd hc k j
  have hv : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  have hh := head_limit_at_level he ho hC hS hX hb hb' k (hl.comp (back_cont j))
    (fun t => piece_nn hd hp k j (back j t)) (piece_away hd k j g) hε
  filter_upwards [hh] with i hi
  rw [back_row (o.ordered _) hv,back_simplex hv hl] at hi
  exact hi

theorem rank_upper_at_level (he : EHAt (stride (b+o.loss))) (ho : o.Allowed) (hC : ShieldBound C)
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
    (eventually_all_finset _).mpr fun _ hj => piece_limit_at_level he ho hC hS hX hb hb' k hc hp hη hj
  filter_upwards [hh] with i hi
  unfold samples
  rw [piece_row hd]
  apply le_trans (sum_le_sum hi)
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,hη']
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left (piece_int hd hc hp k) (by positivity : 0 ≤ 4*C^2/b)).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hA hb.le) (integral_nonneg hp))

#print axioms rank_upper_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Finset Limit Four Filter Topology
variable {o : Mode} {X : ℕ} {B D C w v r : ℝ} {F G : ℝ → ℝ}

theorem PairRoom.eventual_at_level (he : EHAt (stride r)) (ho : o.Allowed) (hr : 0 < r) (hr' : r < 1) :
    ∀ᶠ X in atTop, GoodBase (X) → PairRoom o X r := by
  filter_upwards [ho.stage hr,room_eventual hr hr',
    (ho.ratio_limit_at_level he).eventually (gt_mem_nhds (by norm_num : (1:ℝ)<2)),
    (Test.totalRapid_at_level he 0).to_zero.eventually (gt_mem_nhds zero_lt_one)]
      with X hs hb ht hy hX
  exact ⟨hs hX,hb,ht.le,hy.le⟩

#print axioms PairRoom.eventual_at_level
end EHReflect.Arithmetic

namespace EHReflect.Arithmetic
open Short Limit Filter Topology
variable {ι : Type*} {S : ι → ℕ} {u : Ultrafilter ι} {d : ℝ}

theorem mixed_at_level (j k : ℕ) (he : EHAt (stride ((Four.width j+Four.width k)/4))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ι), GoodBase (S i))
    (hd : 0 < d) (hd' : d ≤ 1/12)
    (hl : 2*d ≤ (Four.width j + Four.width k)/4) :
    Tendsto (fun i => ((board (S i)).switched d).eval (mixed j k)) u (𝓝 1) := by
  let J := Test.purePair (halfLane j) (halfLane k)
  let δ := (Four.width j + Four.width k)/4
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hδ : 0 < δ := by unfold δ; linarith [Four.width_pos j,Four.width_pos k]
  obtain ⟨A,hA⟩ := half_ctrl j
  obtain ⟨B,hB⟩ := half_ctrl k
  have ht : ∀ᶠ i in (u : Filter ι), J.ShortTest o (S i) 0 {1} δ (A*B) := by
    filter_upwards [hS.eventually window_eventual] with i hi
    apply Test.pair_short hA hB _ hi.log_pos
    change _ ≤ 1-2*d-δ
    unfold δ
    linarith only [hl]
  have hv : Tendsto (fun i => J.value (S i) 0 {1}) u (𝓝 1) := by
    simp only [J,Test.pair_value]
    simpa only [one_mul] using ((half_norm j).comp hS).mul ((half_norm k).comp hS)
  have hh := Test.observe_limit_at_level (J:=fun _ => J) (K:=fun _ => {1}) he ho hδ hS hX ht hv
  apply hh.congr'
  refine Eventually.of_forall fun i => ?_
  dsimp only [J]
  rw [Mode.count_mixed hd hd',Test.pair_observed]
  rfl

#print axioms mixed_at_level
end EHReflect.Arithmetic
