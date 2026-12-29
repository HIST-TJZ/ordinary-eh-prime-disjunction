import EHReflect.OpenCostCross224
import EHReflect.FlipEstimate
import EHReflect.OneEstimate
noncomputable section
namespace EHReflect.Arithmetic.Test224
open Short Finset Pack Opened Filter Topology Classical
open Short Pack Finset Opened

variable {X m Y Z k p : ℕ} {K : Finset ℕ} {z : Data} {J : Test224}

theorem useY_mem (J : Test224) (h : p ∈ insert 1 (primes X)) :
    J.useY p ∈ insert 1 (primes X) := by
  unfold useY
  split
  · exact h
  · exact mem_insert_self _ _

theorem useZ_mem (J : Test224) (h : p ∈ insert 1 (primes X)) :
    J.useZ p ∈ insert 1 (primes X) := by
  unfold useZ
  split
  · exact mem_insert_self _ _
  · exact h

theorem foot_y (J : Test224) (p : ℕ) :
    foot (J.useY p) = if J.side then foot p else ∅ := by simp [useY,apply_ite foot]
theorem foot_z (J : Test224) (p : ℕ) :
    foot (J.useZ p) = if J.side then ∅ else foot p := by simp [useZ,apply_ite foot]

def chosen (J : Test224) (Y Z k : ℕ) (K : Finset ℕ) (z : Data) :=
  z.1 ∈ selections Y k ∧ z.2.1 ∈ K ∧
    (J.useY z.2.1 ∣ Y/z.1.prod ∧ J.useZ z.2.1 ∣ Z) ∧
    z.2.2.1 ∈ Lane.pairs (Y/z.1.prod/J.useY z.2.1).primeFactors ∧
    z.2.2.2 ∈ Lane.pairs (Z/J.useZ z.2.1).primeFactors

theorem selection_leftover {l : List ℕ} (hy : Squarefree Y) (hl : l ∈ selections Y k) :
    (Y/l.prod).primeFactors = Y.primeFactors \ l.toFinset := by
  rw [leftover hy (selection_dvd hy.ne_zero hl)]
  have hh := selections_mem.mp hl
  have he : l.prod.primeFactors = l.toFinset := by
    rw [← word_product hh.2.1,val_factors (primes_mono (factors_prime _) hh.2.2)]
  rw [he]

theorem chosen_iff (h : Routed X m Y Z) (hk : K ⊆ insert 1 (primes X)) :
    active X m k K J.side Y Z z ↔ J.chosen Y Z k K z := by
  rw [active_iff h hk,firstSet,lastSet,frame h.diff,← foot_y,← foot_z]
  have ha (hl : z.1 ∈ selections Y k) (hp : z.2.1 ∈ K) :
      (foot (J.useY z.2.1) ⊆ Y.primeFactors \ z.1.toFinset ∧
        foot (J.useZ z.2.1) ⊆ Z.primeFactors ∧
        total z.2.2.1 ⊆ (Y.primeFactors \ z.1.toFinset) \ foot (J.useY z.2.1) ∧
        total z.2.2.2 ⊆ Z.primeFactors \ foot (J.useZ z.2.1)) ↔
      (J.useY z.2.1 ∣ Y/z.1.prod ∧ J.useZ z.2.1 ∣ Z) ∧
        z.2.2.1 ∈ Lane.pairs (Y/z.1.prod/J.useY z.2.1).primeFactors ∧
        z.2.2.2 ∈ Lane.pairs (Z/J.useZ z.2.1).primeFactors := by
    have h₁ := J.useY_mem (hk hp)
    have h₂ := J.useZ_mem (hk hp)
    have ht := h.y.squarefree_of_dvd (Nat.div_dvd_of_dvd (selection_dvd h.y.ne_zero hl))
    rw [← selection_leftover h.y hl,← foot_dvd h₁ ht.ne_zero,← foot_dvd h₂ h.z.ne_zero,
      ← and_assoc, and_congr_right_iff]
    rintro ⟨hd,hz⟩
    rw [pairs_iff,pairs_iff,leftover ht hd,leftover h.z hz,foot_factors h₁,foot_factors h₂]
  constructor
  · rintro ⟨hl,hp,hn,hu,he⟩
    have hh := selections_mem.mpr ⟨hl,hn,hu⟩
    exact ⟨hh,hp,(ha hh hp).mp he⟩
  · rintro ⟨hl,hp,he⟩
    obtain ⟨hl',hn,hu⟩ := selections_mem.mp hl
    exact ⟨hl',hp,hn,hu,(ha hl hp).mpr he⟩

open Short Pack Finset Opened

abbrev Labels := Σ _ : List ℕ, Σ _ : ℕ, Slots × Slots
def unpack (z : Labels) : Data := (z.1,z.2.1,z.2.2)
def label (z : Data) : Labels := ⟨z.1,z.2.1,z.2.2⟩

def table (J : Test224) (Y Z k : ℕ) (K : Finset ℕ) : Finset Labels :=
  (selections Y k).sigma fun l =>
    (K.filter fun p => J.useY p ∣ Y/l.prod ∧ J.useZ p ∣ Z).sigma fun p =>
      Lane.pairs (Y/l.prod/J.useY p).primeFactors ×ˢ Lane.pairs (Z/J.useZ p).primeFactors

variable {X m Y Z k n : ℕ} {K : Finset ℕ} {z : Data} {J : Test224} {o : Mode}

theorem table_mem : label z ∈ J.table Y Z k K ↔ J.chosen Y Z k K z := by
  simp only [table,mem_sigma,mem_product,mem_filter,label,chosen,and_assoc]

theorem actual_table (J : Test224) (h : Squarefree Y) (X Z k : ℕ) (K : Finset ℕ) :
    J.actual X k K Y Z =
    ∑ z ∈ J.table Y Z k K, J.coeff X (unpack z) := by
  rw [actual,prefix_words h,table,sum_sigma]
  apply sum_congr rfl
  intro l _
  rw [residual,← sum_filter,mul_sum,sum_sigma]
  apply sum_congr rfl
  intro p _
  rw [Lane224.actual_sum,Lane224.actual_sum,sum_mul_sum,mul_sum,mul_sum,sum_product]
  apply sum_congr rfl
  intro A _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro B _
  simp only [coeff,unpack]
  ring

theorem index_eq (J : Test224) (h : Routed X m (o.Y X n) (o.Z X n))
    (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    J.indexSum o X m k K n = J.actual X k K (o.Y X n) (o.Z X n) := by
  rw [actual_table J h.y,indexSum]
  simp only [Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun z _ => label z)
  · intro z hz
    exact table_mem.mpr ((chosen_iff h hk).mp (mem_filter.mp hz))
  · intro a _ b _ h'
    exact congrArg unpack h'
  · intro w hw
    refine ⟨unpack w,mem_filter.mpr ((chosen_iff h hk).mpr (table_mem.mp ?_)),rfl⟩
    exact hw
  · intro _ _
    rfl

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test224}

def inflow (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m *
    (o.price X m n * (if passSmall X n then J.indexSum o X m k K n else 0))

def outgoing (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m * J.opened o X m k K

def original (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ n ∈ (board X).domain, o.mass (board X) n * J.actual X k K (o.Y X n) (o.Z X n)

theorem outgoing_sum (h : Stage o X δ) (J : Test224) (k : ℕ) (K : Finset ℕ) :
    J.outgoing o X k K = ∑ n ∈ ambient X, J.inflow o X k K n := by
  rw [outgoing]
  simp only [inflow]
  rw [sum_comm (s:=ambient X)]
  apply sum_congr rfl
  intro m hm
  rw [opened_eq,(h.room m hm).toLocation.primeSum_eq,mul_sum]

theorem ShortTest.inflow_eq (t : J.ShortTest o X k K δ M) (h : Stage o X δ)
    (hn : Whole X n) :
    J.inflow o X k K n = o.mass (board X) n * J.actual X k K (o.Y X n) (o.Z X n) := by
  rw [inflow,o.mass_price (ambient_mem.mpr ⟨hn.range.1,hn.central⟩),sum_mul]
  apply sum_congr rfl
  intro m hm
  rw [if_pos hn.small,mul_assoc]
  by_cases hp : o.present X m n
  · rw [J.index_eq (hn.routed (h.room m hm).toLocation hp.1) t.set k]
  · rw [Mode.price,if_neg hp,zero_mul,zero_mul]

theorem inflow_zero (h : ¬ passSmall X n) (J : Test224) (o : Mode) (k : ℕ) (K : Finset ℕ) :
    J.inflow o X k K n = 0 := by simp only [inflow,if_neg h,mul_zero,sum_const_zero]

variable {X n m k : ℕ} {o : Mode} {J : Test224} {K : Finset ℕ} {M δ : ℝ}

theorem ShortTest.index_bound (t : J.ShortTest o X k K δ M)
    (hX : 36 ≤ X) (hn : n ∈ ambient X) (m : ℕ) :
    |J.indexSum o X m k K n| ≤ M * peak X n ^ (2*(k+5)) := by
  simp only [Test224.indexSum,Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (matches_card o hX hn t.set m k J.side) t.nn)
  rw [mul_comm M,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ he => t.bound _ (live_mem.mp (mem_filter.mp he).1).1

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test224}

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

def flipOpened (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :=
  (expansion X k K).dispatch (lastSet J.side) (firstSet J.side) o X m (J.coeff X)

def flipIndex (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ z ∈ (expansion X k K).live X m,
    J.coeff X z * o.event X n (lastSet J.side z) (firstSet J.side z)

theorem flip_opened_eq (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :
    J.flipOpened o X m k K =
    o.primeSum X m (fun n => if passSmall X n then J.flipIndex o X m k K n else 0) := by
  classical
  unfold flipOpened dispatch Mode.screened Mode.primeSum flipIndex
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  · simp

variable {o : Mode} {δ M : ℝ} {X m n k : ℕ} {K : Finset ℕ} {J : Test224}

theorem ShortTest.flip_open_cost224 (t : J.ShortTest o X k K δ M) (h : o.Room224 X m δ) :
    |J.flipOpened o X m k K - normalVolume X m * J.main X k K| ≤
      M * (Test.cost224 δ k X * (X/m)) := by
  rw [← forecast]
  exact (expansion_bound t.set k).compare224 (expansion_valid t.set k) h
    (Test.flipped_assignment X k m K J.side) t.nn t.bound (t.support m)


theorem flip_index_eq (J : Test224) (h : Routed X m (o.Z X n) (o.Y X n))
    (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    J.flipIndex o X m k K n = J.actual X k K (o.Z X n) (o.Y X n) := by
  rw [actual_table J h.y,flipIndex]
  simp only [Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  apply sum_bij (fun z _ => label z)
  · intro z hz
    obtain ⟨hz,hy,hw⟩ := mem_filter.mp hz
    exact table_mem.mpr ((chosen_iff h hk).mp ⟨hz,hw,hy⟩)
  · intro a _ b _ h'
    exact congrArg unpack h'
  · intro w hw
    have hh : label (unpack w) ∈ J.table (o.Z X n) (o.Y X n) k K := hw
    obtain ⟨hz,hy,hz'⟩ := (chosen_iff h hk).mpr (table_mem.mp hh)
    exact ⟨unpack w,mem_filter.mpr ⟨hz,hz',hy⟩,rfl⟩
  · intro _ _
    rfl

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test224}

theorem ShortTest.flip_index_bound (t : J.ShortTest o X k K δ M)
    (hX : 36 ≤ X) (hn : n ∈ ambient X) (m : ℕ) :
    |J.flipIndex o X m k K n| ≤ M * peak X n ^ (2*(k+5)) := by
  simp only [Test224.flipIndex,Mode.event_eq,mul_ite,mul_one,mul_zero,← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (flip_matches_card o hX hn t.set m k J.side) t.nn)
  rw [mul_comm M,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun _ he => t.bound _ (live_mem.mp (mem_filter.mp he).1).1

variable {o : Mode} {X n m k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test224}

def flipInflow (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m *
    (o.price X m n * (if passSmall X n then J.flipIndex o X m k K n else 0))

def flipOutgoing (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ m ∈ o.multipliers X, o.factorMark X m * J.flipOpened o X m k K

def flipOriginal (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  ∑ n ∈ (board X).domain, o.mass (board X) n * J.actual X k K (o.Z X n) (o.Y X n)

theorem flip_outgoing_sum (h : Stage o X δ) (J : Test224) (k : ℕ) (K : Finset ℕ) :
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

theorem flip_inflow_zero (h : ¬ passSmall X n) (J : Test224) (o : Mode) (k : ℕ) (K : Finset ℕ) :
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

def reference (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  normalVolume X 1 * J.main X k K * o.ratio X

def observed (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  o.count (board X) (J.actual X k K)

def value (J : Test224) (X k : ℕ) (K : Finset ℕ) := (factor X)^2 * J.main X k K

variable {o : Mode} {X k : ℕ} {δ M : ℝ} {K : Finset ℕ} {J : Test224}

def flipObserved (J : Test224) (o : Mode) (X k : ℕ) (K : Finset ℕ) :=
  o.count (board X) (fun Y Z => J.actual X k K Z Y)

theorem ShortTest.mean224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.outgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * Test.cost224 δ k X) := by
  have hc := Test.cost224_nn δ k X
  have hm := t.nn
  rw [outgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.toStage.sum_inv
    (show 0 ≤ 3*M*(X*Test.cost224 δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.open_cost224 (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))
theorem ShortTest.flip_mean224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.flipOutgoing o X k K - J.reference o X k K| ≤
      3 * logOne X * M * (X * Test.cost224 δ k X) := by
  have hc := Test.cost224_nn δ k X
  have hm := t.nn
  rw [flipOutgoing,reference,Mode.ratio,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh := mul_le_mul_of_nonneg_left h.toStage.sum_inv
    (show 0 ≤ 3*M*(X*Test.cost224 δ k X) by positivity)
  refine le_trans ?_ (hh.trans (le_of_eq (by ring)))
  rw [mul_sum]
  apply sum_le_sum
  intro m hi
  have he : normalVolume X 1 * J.main X k K * (o.factorMark X m * (1/(m:ℝ))) =
      o.factorMark X m * (normalVolume X m * J.main X k K) := by
    simp only [normalVolume,Nat.cast_one]
    ring
  have ha := h.allowed.mark_bounds hi
  rw [he,← mul_sub,abs_mul,abs_of_nonneg ha.1]
  exact (mul_le_mul ha.2 (t.flip_open_cost224 (h.room m hi)) (abs_nonneg _) (by norm_num)).trans
    (le_of_eq (by ring))


theorem ShortTest.estimate224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.observed o X k K - o.ratio X * J.value X k K| ≤ M * Test.totalError224 δ k X := by
  have ha := (abs_sub_le (J.original o X k K) (J.outgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.discard h.toStage) (t.mean224 h))
  have he : J.observed o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.original o X k K - J.reference o X k K) := by
    change (board X).scale * J.original o X k K - _ = _
    rw [value,← h.toStage.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := Test.cost224_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.toStage.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + Test.cost224 δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold Test.totalError224 Test.orderCost orderCost
    ring

theorem ShortTest.flip_estimate224 (t : J.ShortTest o X k K δ M) (h : Stage224 o X δ) :
    |J.flipObserved o X k K - o.ratio X * J.value X k K| ≤ M * Test.totalError224 δ k X := by
  have ha := (abs_sub_le (J.flipOriginal o X k K) (J.flipOutgoing o X k K) (J.reference o X k K)).trans
    (add_le_add (t.flip_discard h.toStage) (t.flip_mean224 h))
  have he : J.flipObserved o X k K - o.ratio X * J.value X k K =
      (board X).scale * (J.flipOriginal o X k K - J.reference o X k K) := by
    change (board X).scale * J.flipOriginal o X k K - _ = _
    rw [value,← h.toStage.normalized,reference]
    ring
  rw [he,abs_mul,abs_of_nonneg (board X).nn]
  refine (mul_le_mul_of_nonneg_left ha (board X).nn).trans ?_
  have hl := logOne_pos X
  have hd := rejectCost_nn (orderCost k) X
  have hc := Test.cost224_nn δ k X
  have hm := t.nn
  have hh := mul_le_mul_of_nonneg_left h.toStage.scale_le
    (show 0 ≤ M * (3*logOne X * (rejectCost (orderCost k) X + Test.cost224 δ k X)) by positivity)
  refine le_trans (le_of_eq ?_) (hh.trans (le_of_eq ?_))
  · ring
  · unfold Test.totalError224 Test.orderCost orderCost
    ring



#print axioms ShortTest.estimate224
#print axioms ShortTest.flip_estimate224
end EHReflect.Arithmetic.Test224
