import EHReflect.HeadValue
import EHReflect.ObserveUpper

/-! The actual upper bound for a rank test supported away from
the first-coordinate face. Same constant in every rank and mode. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology MeasureTheory

variable {ι : Type*} {u : Filter ι} {S : ι → ℕ} {o : Mode}
    {C b ε : ℝ} {g : Parts → ℝ}

theorem head_limit (he : OrdinaryEH) (ho : o.Allowed) (hC : ShieldBound C)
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
  have hu := ((top_plus_limit he k hc (hh.face hd) η).comp hS).const_mul D
  have hf := Test.observe_upper (J:=fun _ => J) (K:=fun _ => {1}) he ho hd hS hX ht hv hu
    (half_pos hε)
  filter_upwards [hf,hS.eventually (head_actual ho hb hη hc hp hh k)] with i hi ha
  apply ha.trans
  apply hi.trans_eq
  rw [mul_add,hη',add_assoc,add_halves]

#print axioms head_limit
end EHReflect.Arithmetic
