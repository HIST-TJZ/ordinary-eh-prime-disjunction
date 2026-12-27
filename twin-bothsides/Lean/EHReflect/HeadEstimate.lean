import EHReflect.Charges
import EHReflect.ShieldBound

/-! The head bound on actual ranks, with a uniform prefix test and
a support cost leaving fixed positive slack for ordinary EH. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Filter Topology

variable {o : Mode} {b η B : ℝ} {k X : ℕ} {g : Parts → ℝ}

theorem head_actual (ho : o.Allowed) (hb : 0 < b) (hη : 0 < η)
    (hc : Continuous g) (hp : ∀ t, 0 ≤ g t) (hh : Away (b+o.loss) g) (k : ℕ) :
    ∀ᶠ X in atTop, (o.row (board X)).eval (marked o.a o.c b k g) ≤
      (headTest b (b+o.loss) η g).observed o X k {1} := by
  have hd := add_pos_of_pos_of_nonneg hb ho.loss_nonneg
  filter_upwards [prefix_cont k hc hη,log_gap_zero.eventually
    (gt_mem_nhds hd)] with X hf hX
  rw [Mode.count_prime ho,board_L,headTest,Test.plain_charge]
  let f := fun (x : Parts) (T : ℕ) =>
    if T.Prime then part (Real.log X) T * g (part (Real.log X) T :: x) else 0
  let G := fun Z => sieve (Real.log X) (sieveProfile b) Z ^ 2
  rw [← Mode.charge_right o X k f G]
  apply ho.charge_mono
  intro x T Z ht _ _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (head_dominates hp hη hd hh ht hX.le (hf _ _ ht)) (shield_nn _ _ _)

theorem head_short (ho : o.Allowed) (hb : 0 < b) (hη : 0 < η)
    (hp : ∀ t, 0 ≤ g t) (hB : 0 ≤ B)
    (hg : ∀ x : Parts, x.length = k → inBox x → |g (topUp x)| ≤ B)
    (hl : 0 < Real.log X) :
    (headTest b (b+o.loss) η g).ShortTest o X k {1} (b+o.loss) (B+η) := by
  have hτ := ho.loss_nonneg
  have hd := add_pos_of_pos_of_nonneg hb hτ
  apply Test.Local.short _ hl (singleton_subset_iff.mpr (mem_insert_self _ _)) (by positivity)
  intro x hx hx' p hp' he
  obtain rfl := mem_singleton.mp hp'
  change headPay (b+o.loss) η g x ≠ 0 at he
  have hy : 6*(b+o.loss) < 1-x.sum := by
    by_contra hn
    exact he (if_neg hn)
  refine ⟨1,1,2*((1-x.sum)/4),2*b,shield_ctrl (by linarith),shield_ctrl hb,?_,?_⟩
  · change |headPay (b+o.loss) η g x| * _ ≤ _
    rw [one_mul,mul_one,abs_of_nonneg (headPay_nn hp hη hd x),headPay,if_pos hy]
    exact (mul_le_of_le_one_left (add_nonneg (hp _) hη.le)
      (sub_le_self _ (box_sum_nonneg hx'))).trans (add_le_add_right
        ((le_abs_self _).trans (hg _ hx hx')) _)
  · rw [coord,part_one]
    linarith only [hτ,hy]

#print axioms head_actual
#print axioms head_short
end EHReflect.Arithmetic
