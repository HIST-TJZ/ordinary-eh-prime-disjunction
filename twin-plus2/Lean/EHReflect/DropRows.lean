import EHReflect.Inflow
import EHReflect.TagCount
import EHReflect.Rejected

/-! No assumptions of independence on discarded integers. Each
integer belongs to at most tau(n) charts. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Finset Classical

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

def orderCost (k : ℕ) := 2*(k+5)+1

theorem ShortTest.inflow_bound (t : J.ShortTest o X k K δ M) (h : Stage o X δ)
    (hn : n ∈ ambient X) :
    |J.inflow o X k K n| ≤ 3 * logOne X * M * peak X n ^ orderCost k := by
  let D := (o.multipliers X).filter fun m => o.present X m n
  let F (m : ℕ) := o.factorMark X m * (o.price X m n * (if passSmall X n then
    J.indexSum o X m k K n else 0))
  have he : ∑ m ∈ D, F m = J.inflow o X k K n := by
    apply sum_subset (filter_subset _ _)
    intro m hm he
    have hp : ¬ o.present X m n := fun e => he (mem_filter.mpr ⟨hm,e⟩)
    simp only [F,Mode.price,if_neg hp,zero_mul,mul_zero]
  have hd : D ⊆ n.divisors := by
    intro m hm
    obtain ⟨ha,hb⟩ := mem_filter.mp hm
    exact Nat.mem_divisors.mpr ⟨Mode.present_dvd (h.room m ha).toLocation hb,
      Nat.ne_of_gt (mem_Icc.mp (ambient_mem.mp hn).1).1⟩
  have hd' : (D.card:ℝ) ≤ peak X n :=
    (show (D.card:ℝ) ≤ tau n by unfold tau; exact_mod_cast card_le_card hd).trans (peak_base _ _)
  have hl := logOne_pos X
  have hp := peak_pos X n
  have hm := t.nn
  rw [← he,orderCost,pow_succ,← mul_assoc,mul_comm _ (peak X n)]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd' (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro m hD
  have hi := (mem_filter.mp hD).1
  have ha := h.allowed.mark_bounds hi
  have hb := ((h.room m hi).toLocation.price_le hn).trans
    (show Real.log X ≤ logOne X by unfold logOne; linarith)
  have hc : |if passSmall X n then J.indexSum o X m k K n else 0| ≤
      M * peak X n ^ (2*(k+5)) := by
    split
    · exact t.index_bound h.base.ge hn m
    · rw [abs_zero]; positivity
  simp only [F,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (Mode.price_nn _ _ _ _)]
  rw [mul_assoc (3:ℝ) (logOne X) M,mul_assoc (3:ℝ),mul_assoc (logOne X)]
  exact mul_le_mul ha.2 (mul_le_mul hb hc (abs_nonneg _) hl.le)
    (mul_nonneg (Mode.price_nn _ _ _ _) (abs_nonneg _)) (by norm_num)

theorem ShortTest.discard (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.original o X k K - J.outgoing o X k K| ≤
      3 * logOne X * M * (X * rejectCost (orderCost k) X) := by
  have hl := logOne_pos X
  have hm := t.nn
  have he : (board X).domain = (ambient X).filter (Whole X) := by
    ext n
    rw [board_mem,mem_filter]
    exact ⟨fun h => ⟨ambient_mem.mpr ⟨h.range.1,h.central⟩,h⟩,And.right⟩
  rw [original,he,sum_filter,outgoing_sum h,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reject_weight h.base (orderCost k))
    (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hp := peak_pos X n
  have hr := reject_nn X n
  by_cases hw : Whole X n
  · rw [if_pos hw,t.inflow_eq h hw,sub_self,abs_zero]
    positivity
  rw [if_neg hw,zero_sub,abs_neg]
  by_cases hs : passSmall X n
  · have ht : rejected X n := Classical.byContradiction fun e =>
      hw ⟨h.base.ge,h.base.multi,(ambient_mem.mp hn).2,hs,e⟩
    rw [reject,if_pos ht,one_mul]
    exact t.inflow_bound h hn
  · rw [inflow_zero hs,abs_zero]
    positivity

#print axioms ShortTest.discard
end EHReflect.Arithmetic.Test
