import EHReflect.OppBand

/-! Sum all available bands before bounding the change of the moving center. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory Four
open scoped ContDiff

variable {o : Mode} {X k N i : ℕ} {δ b r D B C : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem AbsRoom.flip_band_cost (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) (i : ℕ) :
    o.flipCharge X k (envelope X r b f F i) ≤ envelopeCost o X k δ b r D B C f := by
  unfold envelope
  rw [Mode.flip_charge_add,Mode.flip_charge_mul]
  exact (add_le_add (h.flip_boost hC hf i) (h.flip_simple hC i)).trans_eq (by
    unfold envelopeCost envelopeRate
    ring)

theorem AbsRoom.flip_absolute (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) :
    o.flipCharge X k (absolutePay X r b f F) ≤ 2 * envelopeCost o X k δ b r D B C f := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => dy i * envelope X r b f F i x T Z
  have he : o.flipCharge X k (absolutePay X r b f F) ≤
      o.flipCharge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.flip_charge_mono fun x T Z _ ht _ => h.point hn F x T Z ht
  rw [Mode.flip_charge_sum] at he
  apply he.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dy_total N) (h.cost_nn hC B))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.flip_charge_mul]
  exact mul_le_mul_of_nonneg_left (h.flip_band_cost hC hf i) (dy_pos _).le


#print axioms AbsRoom.flip_band_cost
#print axioms AbsRoom.flip_absolute
end EHReflect.Arithmetic
