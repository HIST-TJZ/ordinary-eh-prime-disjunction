import EHReflect.OppBatch
import EHReflect.ShortBands
noncomputable section
namespace EHReflect.Arithmetic.Batch
open Short Limit Finset Filter Topology MeasureTheory Moments Resolution.SizedLimit
open scoped ContDiff
variable {X k : ℕ} {δ M w E D b C : ℝ} {J : Batch} {o : Mode} {f : Parts → ℝ}

theorem Ready.flipIncome_guard (h : J.Ready X M w E) (hr : Stage o X δ)
    (hC : Guard X C) (hb : Sized X b) (hf : PrefixBound f k D)
    (hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+w+2*b ≤ 1-o.loss-δ) (s : Bool) :
    J.flipIncome s f b o X k ≤ o.ratio X * (E * (C/b * probe X k f)) +
      D*M * Test.totalError δ k X := by
  let R := fun _ : Parts => shield b
  have hh := hr.base.window
  have ht : (J.pairedTest s f R).ShortTest o X k J.K δ (D*M) :=
    h.pair hh.log_pos hf.pos (fun x hx hx' he =>
      ⟨2*b,shield_ctrl hb.pos,hf.bound x hx hx',hw x hx hx' he⟩) s
  have he := sub_le_iff_le_add'.mp (abs_le.mp (ht.flip_estimate hr)).2
  rw [paired_flipped,paired_value] at he
  refine he.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left ?_ (hr.allowed.ratio_nn _)) _)
  obtain ⟨h₀,h₁⟩ := hC.bound hb
  have hp : probe X k (fun x => f x * Test.norm X (R x)) ≤ C/b * probe X k f := by
    apply probe_upper hh.log_pos
    intro x _ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right h₁ (hf.nonneg _)
  exact mul_le_mul h.upper hp (probe_nn (fun x => mul_nonneg (hf.nonneg x) h₀) _ _)
    h.amount_nn


#print axioms Ready.flipIncome_guard
end EHReflect.Arithmetic.Batch
