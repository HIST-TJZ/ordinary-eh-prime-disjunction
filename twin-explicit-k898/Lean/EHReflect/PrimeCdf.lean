import EHReflect.Threshold

/-! The pre-sieved prime measures on the closed unit interval.
Every atom has positive coordinate. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology

def coord (X p : ℕ) := part (Real.log X) p
def primeWt (X p : ℕ) := (1/(p:ℝ))*coord X p
def upto (X : ℕ) (a : ℝ) := (primes X).filter fun p => coord X p ≤ a
def cum (X : ℕ) (a : ℝ) := ∑ p ∈ upto X a, primeWt X p

variable {X p : ℕ} {a : ℝ}

theorem coord_range (hl : 0 < Real.log X) (hp : p ∈ primes X) :
    coord X p ∈ Set.Ioc (0:ℝ) 1 := by
  have hh := large_mem.mp hp
  exact ⟨div_pos (Real.log_pos (by exact_mod_cast hh.1.one_lt)) hl,
    (div_le_one hl).mpr (Real.log_le_log (by exact_mod_cast hh.1.pos)
      (by exact_mod_cast hh.2.1))⟩

theorem primeWt_nn (X p : ℕ) : 0 ≤ primeWt X p :=
  mul_nonneg (by positivity) (div_nonneg (Real.log_natCast_nonneg p) (Real.log_natCast_nonneg X))

theorem prefix_total (hl : 0 < Real.log X) : ∑ p ∈ primes X, primeWt X p ≤ 2 := by
  have hh := prime_log_le (prime_large X (pre X)) (Y:=X) (fun _ hp => (large_mem.mp hp).2.1)
  rw [← div_le_iff₀ hl,sum_div] at hh
  exact le_trans (le_of_eq (sum_congr rfl (fun p _ => by unfold primeWt coord part; ring))) hh

theorem wt_below (X Y : ℕ) :
    ∑ p ∈ Short.below Y, primeWt X p = mertens Y/Real.log X := by
  rw [mertens_primes,sum_div]
  apply sum_congr rfl
  intro p _
  unfold primeWt coord part
  ring

theorem upto_union (hl : 0 < Real.log X) (ha : a ≤ 1)
    (hw : Real.log (pre X)/Real.log X ≤ a) :
    upto X a ∪ Short.below (pre X) = Short.below (threshold X a) := by
  have hx : 0 < X := by
    have hh := (Real.log_pos_iff (Nat.cast_nonneg X)).mp hl
    exact_mod_cast (show (0:ℝ) < X by linarith)
  have hp : pre X ≤ threshold X a := (threshold_mem (pre_pos X) hl).mpr hw
  ext p
  rw [mem_union,upto,mem_filter,large_mem,below_mem,below_mem]
  constructor
  · rintro (⟨⟨hq,_,_⟩,ht⟩|⟨hq,ht⟩)
    · exact ⟨hq,(threshold_mem hq.pos hl).mpr ht⟩
    · exact ⟨hq,ht.trans hp⟩
  · rintro ⟨hq,ht⟩
    rcases le_or_gt p (pre X) with h|h
    · exact Or.inr ⟨hq,h⟩
    · exact Or.inl ⟨⟨hq,ht.trans (threshold_le ha hx),h⟩,(threshold_mem hq.pos hl).mp ht⟩

theorem pre_negligible (he : OrdinaryEH) :
    Tendsto (fun X => mertens (pre X)/Real.log X) atTop (𝓝 0) := by
  have ha : Tendsto pre atTop atTop := by
    unfold pre
    exact tendsto_atTop_mono (fun X => (show depth X < 2^depth X from Nat.lt_two_pow_self).le) depth_top
  have hh := ((mertens_log he).comp ha).mul pre_ratio
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [window_eventual] with X h
  dsimp only [Function.comp_apply]
  rw [← mul_div_assoc,div_mul_cancel₀ _ (zero_lt_one.trans_le h.lower).ne']

theorem cum_limit (he : OrdinaryEH) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    Tendsto (fun X => cum X a) atTop (𝓝 a) := by
  rcases ha.eq_or_lt with rfl|h
  · apply tendsto_const_nhds.congr'
    filter_upwards [window_eventual] with X hw
    have hh : upto X 0 = ∅ := eq_empty_of_forall_not_mem fun p hp =>
      (not_le_of_gt (coord_range hw.log_pos (mem_filter.mp hp).1).1) (mem_filter.mp hp).2
    simp [cum,hh]
  have ht := (threshold_limit he h.le ha').sub (pre_negligible he)
  rw [sub_zero] at ht
  apply ht.congr'
  filter_upwards [window_eventual,pre_ratio.eventually (gt_mem_nhds h)] with X hw hp
  have hd : Disjoint (upto X a) (Short.below (pre X)) := disjoint_left.mpr fun p h₁ h₂ =>
    (not_le_of_gt (large_mem.mp (mem_filter.mp h₁).1).2.2) (below_mem.mp h₂).2
  rw [← wt_below,← wt_below,← upto_union hw.log_pos ha' hp.le,sum_union hd,
    add_sub_cancel_right]
  rfl

#print axioms cum_limit
end EHReflect.Arithmetic
