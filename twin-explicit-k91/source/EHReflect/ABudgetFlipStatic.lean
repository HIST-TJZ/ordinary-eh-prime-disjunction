import EHReflect.ABudgetFlipBand
import EHReflect.ABudgetRateStatic

/-! Sum the static profile on the full range of the least-prime bands. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetFlip
open ABudgetRate (stat stat_nn scale scale_pos pair single_point leadingRate shieldRate)
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

variable {o : Mode} {X k : ℕ} {δ b r D B L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem band_charge (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F) (hh : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hv : 132*K ≤ Real.log (pre X)) (i : ℕ) :
    o.flipCharge X k (pair X r b f F i) ≤ stat o X k δ b r D B L f := by
  have hs := scale_pos
  have h₁ := pulse h hC hf hh hl hv i
  have h₂ := rough_band h hC i
  unfold pair
  rw [Mode.flip_charge_add,Mode.flip_charge_mul,Mode.flip_charge_mul,Mode.flip_charge_mul]
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (inv_pos.mpr hs).le)
    (mul_le_mul_of_nonneg_left h₂ hs.le)).trans_eq ?_
  unfold stat leadingRate
  ring

theorem fixed_profile (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F) (hh : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hv : 132*K ≤ Real.log (pre X)) :
    o.flipCharge X k (absolutePay X r b f F) ≤ 2 * stat o X k δ b r D B L f := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => dy i * pair X r b f F i x T Z
  have he : o.flipCharge X k (absolutePay X r b f F) ≤
      o.flipCharge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.flip_charge_mono fun x T Z _ ht _ => single_point h hn F x T Z ht
  rw [Mode.flip_charge_sum] at he
  apply he.trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (dy_total N) (stat_nn h B L))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.flip_charge_mul]
  exact mul_le_mul_of_nonneg_left (band_charge h hC hf hh hl hv i) (dy_pos _).le


#print axioms band_charge
#print axioms fixed_profile
end EHReflect.Resolution.ABudgetFlip
