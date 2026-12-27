import EHReflect.FlipEstimate
import EHReflect.FlipCount

/-! Upper bound for the alternate marked rank through the same supported head test. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology

theorem Test.flip_plain_charge (o : Mode) (X k : ℕ) (f : Parts → ℝ) (R S : Parts → Lane) :
    (plain f R S).flipObserved o X k {1} = o.flipCharge X k fun x T Z =>
      f x * ((R x).actual (Real.log X) T * (S x).actual (Real.log X) Z) := by
  rw [flipObserved,Mode.flipCharge]
  apply congrArg (o.count (board X))
  funext Y Z
  exact plain_actual _ _ _ _ _ _ _

variable {o : Mode} {b η B : ℝ} {k X : ℕ} {g : Parts → ℝ}

theorem flip_head_actual (ho : o.Allowed) (hb : 0 < b) (hη : 0 < η)
    (hc : Continuous g) (hp : ∀ t, 0 ≤ g t) (hh : Away (b+o.loss) g) (k : ℕ) :
    ∀ᶠ X in atTop, (o.row (board X)).eval (marked o.c o.a b k g) ≤
      (headTest b (b+o.loss) η g).flipObserved o X k {1} := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  filter_upwards [prefix_cont k hc hη,log_gap_zero.eventually
    (gt_mem_nhds hd)] with X hf hX
  rw [Mode.flip_count_prime ho,board_L,headTest,Test.flip_plain_charge]
  let f := fun (x : Parts) (T : ℕ) =>
    if T.Prime then part (Real.log X) T * g (part (Real.log X) T :: x) else 0
  let G := fun Z => sieve (Real.log X) (sieveProfile b) Z ^ 2
  rw [← Mode.flip_charge_right o X k f G]
  apply ho.flip_charge_mono
  intro x T Z ht _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (head_dominates hp hη hd hh ht hX.le (hf _ _ ht)) (shield_nn _ _ _)

#print axioms flip_head_actual
end EHReflect.Arithmetic
