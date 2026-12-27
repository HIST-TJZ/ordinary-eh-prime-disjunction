import EHReflect.SingleBands

/-! An explicit L1 estimate uniform over the smooth profile. It
costs only a single inverse power of the short scale. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Four

def envelopeRate (B C : ℝ) := (3*sqConst B + 4*C)*C
def envelopeCost (o : Mode) (X k : ℕ) (δ b r D B C : ℝ) (f : Parts → ℝ) :=
  o.ratio X * ((envelopeRate B C / r / b) * probe X k f) +
    D*(B^2+1) * Test.totalError δ k X

variable {o : Mode} {X k N i : ℕ} {δ b r D B C : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem envelopeRate_nn (hC : ShieldBound C) (B : ℝ) : 0 ≤ envelopeRate B C := by
  have := hC.pos
  unfold envelopeRate sqConst
  positivity

theorem AbsRoom.cost_nn (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C) (B : ℝ) :
    0 ≤ envelopeCost o X k δ b r D B C f := by
  have h₁ := h.stage.allowed.ratio_nn X
  have h₂ := probe_nn h.prefix_ok.nonneg X k
  have h₃ := h.prefix_ok.pos
  have h₄ := h.size.pos
  have h₅ := h.bands.pos
  have h₆ := Test.totalError_nn δ k X
  have h₇ := envelopeRate_nn hC B
  unfold envelopeCost
  positivity

theorem AbsRoom.band_cost (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) (i : ℕ) :
    o.charge X k (envelope X r b f F i) ≤ envelopeCost o X k δ b r D B C f := by
  unfold envelope
  rw [Mode.charge_add,Mode.charge_mul]
  exact (add_le_add (h.boost hC hf i) (h.simple hC i)).trans_eq (by
    unfold envelopeCost envelopeRate
    ring)

theorem AbsRoom.absolute (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) :
    o.charge X k (absolutePay X r b f F) ≤ 2 * envelopeCost o X k δ b r D B C f := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => dy i * envelope X r b f F i x T Z
  have he : o.charge X k (absolutePay X r b f F) ≤
      o.charge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.charge_mono fun x T Z _ ht _ => h.point hn F x T Z ht
  rw [Mode.charge_sum] at he
  apply he.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dy_total N) (h.cost_nn hC B))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.charge_mul]
  exact mul_le_mul_of_nonneg_left (h.band_cost hC hf i) (dy_pos _).le

#print axioms AbsRoom.absolute
end EHReflect.Arithmetic
