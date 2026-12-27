import EHReflect.ABudgetRate15BaseBand
import EHReflect.ABudgetRate15BaseCore

/-! Sum the static profile on the full range of the least-prime bands. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15Base

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

def stat (o : Mode) (X k : ℕ) (δ b r D B L : ℝ) (f : Parts → ℝ) :=
  o.ratio X * ((leadingRate L/r/b)*probe X k f) +
    D*(scale⁻¹*B^2+scale)*Test.totalError δ k X

variable {o : Mode} {X k : ℕ} {δ b r D B L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem stat_nn (h : AbsRoom o X k δ b r D f) (B L : ℝ) :
    0 ≤ stat o X k δ b r D B L f := by
  have h₁ := h.stage.allowed.ratio_nn X
  have h₂ := probe_nn h.prefix_ok.nonneg X k
  have h₃ := h.prefix_ok.pos
  have h₄ := h.size.pos
  have h₅ := h.bands.pos
  have h₆ := Test.totalError_nn δ k X
  have h₇ := lead_nn L
  have h₈ := scale_pos
  unfold stat
  positivity

theorem band_charge (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F) (hh : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hrough : 1+Real.log (pre X)≤r*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X)) (i : ℕ) :
    o.charge X k (pair X r b f F i) ≤ stat o X k δ b r D B L f := by
  have hs := scale_pos
  have h₁ := pulse h hC hf hh hl hrough hlog hv i
  have h₂ := rough_band h hC i
  unfold pair
  rw [Mode.charge_add,Mode.charge_mul,Mode.charge_mul,Mode.charge_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hs).le)
    (mul_le_mul_of_nonneg_left h₂ hs.le)).trans_eq ?_
  unfold stat leadingRate
  ring

theorem fixed_profile (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F) (hh : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hrough : 1+Real.log (pre X)≤r*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X)) :
    o.charge X k (absolutePay X r b f F) ≤ 2 * stat o X k δ b r D B L f := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => dy i * pair X r b f F i x T Z
  have he : o.charge X k (absolutePay X r b f F) ≤
      o.charge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.charge_mono fun x T Z _ ht _ => single_point h hn F x T Z ht
  rw [Mode.charge_sum] at he
  apply he.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dy_total N) (stat_nn h B L))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.charge_mul]
  exact mul_le_mul_of_nonneg_left (band_charge h hC hf hh hl hrough hlog hv i) (dy_pos _).le


#print axioms stat_nn
#print axioms band_charge
#print axioms fixed_profile

end EHReflect.Resolution.ABudgetRate15Base
