import EHReflect.ABudgetRate15Core
import EHReflect.ABudgetRate15BaseStatic
import EHReflect.ABudgetRate15BaseCore

/-! Sum the static profile on the full range of the least-prime bands. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

open ABudgetRate15Base (stat stat_nn scale scale_pos pair shieldRate band_charge)
variable {o : Mode} {X k : ℕ} {δ b r D B L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem fixed_profile (h : AbsRoom o X k δ b r D f) (hC : Guard X shieldRate)
    (hf : ShortProfile B r r F) (hh : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hrough : 1+Real.log (pre X)≤r*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X)) :
    o.charge X k (absolutePay X r b f F) ≤ stat o X k δ b r D B L f := by
  obtain ⟨N,hn⟩ := h.bands.cover
  let G := fun i x T Z => (dy i/2) * pair X r b f F i x T Z
  have he : o.charge X k (absolutePay X r b f F) ≤
      o.charge X k (fun x T Z => ∑ i ∈ range N, G i x T Z) :=
    h.stage.allowed.charge_mono fun x T Z _ ht _ => by
      refine (single_point h hn F x T Z ht).trans_eq ?_
      apply sum_congr rfl
      intro i _
      unfold G
      ring
  rw [Mode.charge_sum] at he
  apply he.trans
  have hs : ∑ i ∈ range N, dy i / 2 ≤ 1 := by
    simp only [div_eq_mul_inv,← sum_mul]
    linarith only [dy_total N]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hs (stat_nn h B L)).trans_eq (one_mul _))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  unfold G
  rw [Mode.charge_mul]
  exact mul_le_mul_of_nonneg_left (band_charge h hC hf hh hl hrough hlog hv i) (div_nonneg (dy_pos _).le (by norm_num))


#print axioms fixed_profile

end EHReflect.Resolution.ABudgetRate15
