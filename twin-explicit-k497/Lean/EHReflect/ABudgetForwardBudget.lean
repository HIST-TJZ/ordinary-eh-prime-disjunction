import EHReflect.Parity
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Set Path Moments Moments.Completion
open scoped ContDiff

def forwardBudget (A : ℝ) : ℝ := 640000*A

theorem forwardBudget_nn {A : ℝ} (hA : 0 ≤ A) : 0 ≤ forwardBudget A := by
  unfold forwardBudget
  positivity

theorem forwardSharper {m : ℕ} {A M : ℝ} {a : Parts → ℝ}
    (hm : 2 ≤ m) (hA : 0 ≤ A) (ha : Completion a M (width m) 0 A) :
    Almost (fun t => |error (signed M a) t| ≤ forwardBudget A) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ forwardBudget A*width m) := by
  have hb := width_pos hm
  constructor
  · intro n
    filter_upwards [ha.small_signed hb le_rfl hA n] with t ht
    apply ht.trans
    unfold forwardBudget Moments.cutoff
    rw [add_zero, div_le_iff₀ hb]
    nlinarith only [mul_nonneg hA hb.le]
  · intro n
    filter_upwards [ha.small_twice hb le_rfl hA n] with t ht
    apply ht.trans
    unfold forwardBudget Moments.cutoff
    rw [add_zero, div_le_iff₀ hb]
    ring_nf; exact le_rfl

def smallOddCost (A : ℝ) := 16*(6:ℝ)^4*forwardBudget A

#print axioms forwardSharper
end EHReflect.Resolution.ABudget
