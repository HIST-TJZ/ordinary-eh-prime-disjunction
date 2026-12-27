import EHReflect.ListContinuous

/-! An explicit compact exhaustion for the switched pair of columns. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology Set TopologicalSpace

def wordBox (k : ℕ) (u v : ℝ) := {l : Parts | l.length ≤ k ∧ ∀ x ∈ l, x ∈ Icc u v}

theorem compact_box (k : ℕ) (u v : ℝ) : IsCompact (wordBox k u v) := by
  induction k with
  | zero =>
    have h : wordBox 0 u v = {[]} := by ext l; cases l <;> simp [wordBox]
    rw [h]
    exact isCompact_singleton
  | succ k ih =>
    have h : wordBox (k+1) u v = {[]} ∪
        (fun p : ℝ × Parts => p.1 :: p.2) '' (Icc u v ×ˢ wordBox k u v) := by
      ext l
      cases l with
      | nil => simp [wordBox]
      | cons x l =>
        simp only [wordBox,mem_setOf_eq,List.length_cons,Nat.succ_le_succ_iff,
          List.forall_mem_cons,mem_union,mem_singleton_iff,List.cons_ne_nil,false_or,
          mem_image,Prod.exists,Set.mem_prod,List.cons.injEq]
        exact ⟨fun h => ⟨x,l,⟨h.2.1,h.1,h.2.2⟩,rfl,rfl⟩,by
          rintro ⟨_,_,⟨hx,hl,h⟩,rfl,rfl⟩; exact ⟨hl,hx,h⟩⟩
    rw [h]
    exact isCompact_singleton.union ((isCompact_Icc.prod ih).image List.continuous_cons)

theorem min_sum {l : Parts} {u : ℝ} (h : ∀ x ∈ l, u ≤ x) :
    l.length * u ≤ l.sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.forall_mem_cons] at h
    rw [List.length_cons,List.sum_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact add_le_add h.1 (ih h.2)

theorem rank_bound {l : Parts} {u v : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hs : l.sum ≤ v) (hm : u ≤ least l) : l.length ≤ ⌈v/u⌉₊ := by
  have h := (min_sum ((least_ge hu').mp hm)).trans hs
  exact_mod_cast ((le_div_iff₀ hu).mpr h).trans (Nat.le_ceil (v/u))

theorem compact_rough {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (v : ℝ) :
    IsCompact {l : Parts | u ≤ least l ∧ l.sum ≤ v} := by
  refine (compact_box ⌈v/u⌉₊ u v).of_isClosed_subset
    ((isClosed_le continuous_const least_cont).inter (isClosed_le List.continuous_sum continuous_const)) ?_
  intro l hl
  have hm := (least_ge hu').mp hl.1
  exact ⟨rank_bound hu hu' hl.2 hl.1,fun x hx => ⟨hm x hx,
    (List.single_le_sum (fun y hy => hu.le.trans (hm y hy)) x hx).trans hl.2⟩⟩

def core (u v : ℝ) := {l : Interior | u ≤ least l.val ∧ l.val.sum ≤ v}

theorem compact_core {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (v : ℝ) :
    IsCompact (core u v) := by
  rw [IsEmbedding.subtypeVal.isCompact_iff]
  have h : Subtype.val '' core u v = {l : Parts | u ≤ least l ∧ l.sum ≤ v} := by
    ext l
    exact ⟨by rintro ⟨x,hx,rfl⟩; exact hx,fun h =>
      ⟨⟨l,(least_gt zero_lt_one).mp (hu.trans_le h.1)⟩,h,rfl⟩⟩
  rw [h]
  exact compact_rough hu hu' v

abbrev Pair := Interior × Interior
def first (w : Pair) : Parts := w.1.val
def last (w : Pair) : Parts := w.2.val
def inner (w : Pair) := min (least (first w)) (least (last w))

@[fun_prop] theorem fst_cont : Continuous first := continuous_subtype_val.comp continuous_fst
@[fun_prop] theorem snd_cont : Continuous last := continuous_subtype_val.comp continuous_snd
@[fun_prop] theorem inner_cont : Continuous inner :=
  (least_cont.comp fst_cont).min (least_cont.comp snd_cont)

theorem inner_pos (w : Pair) : 0 < inner w :=
  lt_min ((least_gt zero_lt_one).mpr w.1.2) ((least_gt zero_lt_one).mpr w.2.2)

theorem compact_floor {K : Set Pair} (hK : IsCompact K) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ ∀ w ∈ K, u < inner w := by
  rcases K.eq_empty_or_nonempty with rfl|h
  · exact ⟨1/2,by norm_num,by norm_num,by simp⟩
  obtain ⟨w,_,hw⟩ := hK.exists_isMinOn h inner_cont.continuousOn
  exact ⟨min (inner w / 2) (1/2),lt_min (half_pos (inner_pos w)) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),fun x hx =>
      ((min_le_left _ _).trans_lt (half_lt_self (inner_pos w))).trans_le (hw hx)⟩

#print axioms compact_floor
#print axioms compact_core
end EHReflect.Limit
