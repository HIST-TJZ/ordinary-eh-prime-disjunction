import EHReflect.BoardCost
import EHReflect.MeanMark
import EHReflect.DropRows

/-! Ordinary EH applied to the actual normalized reflection board.
The uniform summability is used later across the dyadic bands. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Filter

def totalError (δ : ℝ) (k X : ℕ) :=
  3*logOne X * (rejectCost (orderCost k) X + cost δ k X) * scaleBudget X

theorem totalError_nn (δ : ℝ) (k X : ℕ) : 0 ≤ totalError δ k X :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (logOne_pos _).le)
    (add_nonneg (rejectCost_nn _ _) (cost_nn _ _ _))) (scaleBudget_nn _)

theorem totalRapid (he : OrdinaryEH) (δ : ℝ) (k : ℕ) : Rapid (totalError δ k) :=
  (((Slow.constant 3).mul Slow.log).times
    ((rejectRapid _).plus (costRapid he δ k))).mul scaleBudget_slow

def observed (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  o.count (board X) (J.actual X k K)

def value (J : Test) (X k : ℕ) (K : Finset ℕ) := (factor X)^2 * J.main X k K

variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

theorem ShortTest.estimate (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.observed o X k K - o.ratio X * J.value X k K| ≤ M * totalError δ k X := by
  have ha := (abs_sub_le (J.original o X k K) (J.outgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.discard h) (t.mean h))
  have he : J.observed o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.original o X k K - J.reference o X k K) := by
    change (board X).scale * J.original o X k K - _ = _
    rw [value,← h.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := cost_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + cost δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold totalError
    ring

theorem actual_estimate (he : OrdinaryEH) (ho : o.Allowed) (hδ : 0 < δ) (k : ℕ) :
    Rapid (totalError δ k) ∧ ∀ᶠ X in atTop, GoodBase (X) →
      ∀ (J : Test) (K : Finset ℕ) (M : ℝ), J.ShortTest o X k K δ M →
      |J.observed o X k K - o.ratio X * J.value X k K| ≤ M * totalError δ k X :=
  ⟨totalRapid he δ k,(ho.stage hδ).mono fun _ h hX _ _ _ t => t.estimate (h hX)⟩

#print axioms actual_estimate
end EHReflect.Arithmetic.Test
