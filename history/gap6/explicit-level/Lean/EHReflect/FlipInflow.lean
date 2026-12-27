import EHReflect.FlipTag

/-! On the clean board the reindexed divisors reconstruct the opposite test. Rejected labels obey the same absolute bound. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened Classical

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test}

def flipInflow (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m *
    (o.price X m n * (if passSmall X n then J.flipIndex o X m k K n else 0))

def flipOutgoing (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m * J.flipOpened o X m k K

def flipOriginal (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ n ∈ (board X).domain, o.mass (board X) n * J.actual X k K (o.Z X n) (o.Y X n)

theorem flip_outgoing_sum (h : Stage o X δ) (J : Test) (k : ℕ) (K : Finset ℕ) :
    J.flipOutgoing o X k K = ∑ n ∈ ambient X, J.flipInflow o X k K n := by
  rw [flipOutgoing]
  simp only [flipInflow]
  rw [sum_comm (s:=ambient X)]
  apply sum_congr rfl
  intro m hm
  rw [flip_opened_eq,(h.room m hm).toLocation.primeSum_eq,mul_sum]

theorem ShortTest.flip_inflow_eq (t : J.ShortTest o X k K δ M) (h : Stage o X δ)
    (hn : Whole X n) :
    J.flipInflow o X k K n = o.mass (board X) n * J.actual X k K (o.Z X n) (o.Y X n) := by
  rw [flipInflow,o.mass_price (ambient_mem.mpr ⟨hn.range.1,hn.central⟩),sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [if_pos hn.small,mul_assoc]
  by_cases hp : o.present X m n
  · have hf := hn.routed (h.room m hm).toLocation hp.1
    have hg : Routed X m (o.Z X n) (o.Y X n) := ⟨hf.z,hf.y,hf.last,hf.first,hf.diff.symm⟩
    rw [J.flip_index_eq hg t.set k]
  · rw [Mode.price,if_neg hp,zero_mul,zero_mul]

theorem flip_inflow_zero (h : ¬ passSmall X n) (J : Test) (o : Mode) (k : ℕ) (K : Finset ℕ) :
    J.flipInflow o X k K n = 0 := by simp only [flipInflow,if_neg h,mul_zero,sum_const_zero]

theorem ShortTest.flip_inflow_bound (t : J.ShortTest o X k K δ M) (h : Stage o X δ)
    (hn : n ∈ ambient X) :
    |J.flipInflow o X k K n| ≤ 3 * logOne X * M * peak X n ^ orderCost k := by
  let D := (o.multipliers X).filter fun m => o.present X m n
  let F (m : ℕ) := o.factorMark X m * (o.price X m n * (if passSmall X n then
    J.flipIndex o X m k K n else 0))
  have he : ∑ m ∈ D, F m = J.flipInflow o X k K n := by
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
  have hc : |if passSmall X n then J.flipIndex o X m k K n else 0| ≤
      M * peak X n ^ (2*(k+5)) := by
    split
    · exact t.flip_index_bound h.base.ge hn m
    · rw [abs_zero]; positivity
  simp only [F,abs_mul,abs_of_nonneg ha.1,abs_of_nonneg (Mode.price_nn _ _ _ _)]
  rw [mul_assoc (3:ℝ) (logOne X) M,mul_assoc (3:ℝ),mul_assoc (logOne X)]
  exact mul_le_mul ha.2 (mul_le_mul hb hc (abs_nonneg _) hl.le)
    (mul_nonneg (Mode.price_nn _ _ _ _) (abs_nonneg _)) (by norm_num)

theorem ShortTest.flip_discard (t : J.ShortTest o X k K δ M) (h : Stage o X δ) :
    |J.flipOriginal o X k K - J.flipOutgoing o X k K| ≤
      3 * logOne X * M * (X * rejectCost (orderCost k) X) := by
  have hl := logOne_pos X
  have hm := t.nn
  have he : (board X).domain = (ambient X).filter (Whole X) := by
    ext n
    rw [board_mem,mem_filter]
    exact ⟨fun h => ⟨ambient_mem.mpr ⟨h.range.1,h.central⟩,h⟩,And.right⟩
  rw [flipOriginal,he,sum_filter,flip_outgoing_sum h,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (reject_weight h.base (orderCost k))
    (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hp := peak_pos X n
  have hr := reject_nn X n
  by_cases hw : Whole X n
  · rw [if_pos hw,t.flip_inflow_eq h hw,sub_self,abs_zero]
    positivity
  rw [if_neg hw,zero_sub,abs_neg]
  by_cases hs : passSmall X n
  · have ht : rejected X n := Classical.byContradiction fun e =>
      hw ⟨h.base.ge,h.base.multi,(ambient_mem.mp hn).2,hs,e⟩
    rw [reject,if_pos ht,one_mul]
    exact t.flip_inflow_bound h hn
  · rw [flip_inflow_zero hs,abs_zero]
    positivity

#print axioms ShortTest.flip_inflow_eq
#print axioms ShortTest.flip_discard
end EHReflect.Arithmetic.Test
