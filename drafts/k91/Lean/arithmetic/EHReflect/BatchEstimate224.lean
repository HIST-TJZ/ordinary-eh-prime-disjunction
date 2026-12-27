import EHReflect.BatchEstimate
import EHReflect.Shield224
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit


namespace Batch

def income224 (J : Batch) (s : Bool) (f : Parts → ℝ) (b : ℝ) (o : Mode) (X k : ℕ) :=
  o.charge X k (J.outcome s f (fun _ => shield224 b) (Real.log X))

variable {X k : ℕ} {δ M w E D b C : ℝ} {J : Batch} {o : Mode} {f : Parts → ℝ}



theorem Ready.income_le224 (h : J.Ready X M w E) (hr : Stage224 o X δ)
    (h₀ : 0 ≤ Test.norm X (shield224 b)) (h₁ : Test.norm X (shield224 b) ≤ C/b) (hb : 0<b) (hf : PrefixBound f k D)
    (hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+w+2*b ≤ 1-o.loss-δ) (s : Bool) :
    J.income224 s f b o X k ≤ o.ratio X * (E * (C/b * probe X k f)) +
      D*M * Test.totalError224 δ k X := by
  let R := fun _ : Parts => shield224 b
  have hh := hr.toStage.base.window
  have ht : (J.pairedTest s f R).ShortTest o X k J.K δ (D*M) :=
    h.pair hh.log_pos hf.pos (fun x hx hx' he =>
      ⟨2*b,shield224_ctrl hb,hf.bound x hx hx',hw x hx hx' he⟩) s
  have he := sub_le_iff_le_add'.mp (abs_le.mp (ht.estimate224 hr)).2
  rw [paired_observed,paired_value] at he
  refine he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (hr.toStage.allowed.ratio_nn _)) _)
  have hp : probe X k (fun x => f x * Test.norm X (R x)) ≤ C/b * probe X k f := by
    apply probe_upper hh.log_pos
    intro x _ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (hf.nonneg _)
  exact mul_le_mul h.upper hp (probe_nn (fun x => mul_nonneg (hf.nonneg x) h₀) _ _)
    h.amount_nn

theorem weighted_first224 (J : Batch) (f : Parts → ℝ) (b : ℝ) (o : Mode) (X k : ℕ) :
    J.income224 true f b o X k =
    o.charge X k (fun x T Z => f x * (J.read (Real.log X) T * shieldAt224 X b Z)) := rfl

theorem weighted_last224 (J : Batch) (f : Parts → ℝ) (b : ℝ) (o : Mode) (X k : ℕ) :
    J.income224 false f b o X k =
    o.charge X k (fun x T Z => f x * (shieldAt224 X b T * J.read (Real.log X) Z)) := rfl

#print axioms Ready.income_le224
end Batch
end EHReflect.Arithmetic
