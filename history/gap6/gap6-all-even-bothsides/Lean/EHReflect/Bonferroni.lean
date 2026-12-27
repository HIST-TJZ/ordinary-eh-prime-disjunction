import EHReflect.ShortKernel

/-! At a binary input, the error from truncation is controlled by the
last retained layer. Cancel pairs using one hit. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {α : Type*}

def deck (P : Finset α) (k : ℕ) := P.powerset.filter fun S => S.card ≤ k
def edge (P : Finset α) (k : ℕ) := P.powerset.filter fun S => S.card = k

def incl (P : Finset α) (k : ℕ) (a : α → ℝ) :=
  ∑ S ∈ deck P k, (-1:ℝ)^S.card * ∏ p ∈ S, a p
def layer (P : Finset α) (k : ℕ) (a : α → ℝ) :=
  ∑ S ∈ edge P k, ∏ p ∈ S, a p

theorem deck_mem {P S : Finset α} {k : ℕ} :
    S ∈ deck P k ↔ S ⊆ P ∧ S.card ≤ k := by rw [deck,mem_filter,mem_powerset]
theorem edge_mem {P S : Finset α} {k : ℕ} :
    S ∈ edge P k ↔ S ⊆ P ∧ S.card = k := by rw [edge,mem_filter,mem_powerset]

variable [DecidableEq α]

theorem incl_cancel {P : Finset α} {p : α} (h : p ∉ P) {a : α → ℝ}
    (ha : a p = 1) (k : ℕ) : incl (insert p P) k a = (-1:ℝ)^k * layer P k a := by
  rw [incl,deck,sum_filter,sum_powerset_insert h,← sum_add_distrib,layer,edge,sum_filter,mul_sum]
  apply sum_congr rfl
  intro S hs
  have hh : p ∉ S := fun e => h (mem_powerset.mp hs e)
  rw [card_insert_of_not_mem hh,prod_insert hh,ha,one_mul,pow_succ]
  rcases lt_trichotomy S.card k with h₁|h₁|h₁
  · rw [if_pos h₁.le,if_pos (show S.card+1 ≤ k from h₁),if_neg h₁.ne]
    ring
  · rw [h₁,if_pos le_rfl,if_neg (show ¬ k+1 ≤ k by omega),if_pos rfl,add_zero]
  · rw [if_neg (not_le_of_gt h₁),if_neg (show ¬ S.card+1 ≤ k by omega),if_neg h₁.ne']
    simp

omit [DecidableEq α] in
theorem incl_empty_hits (P : Finset α) {a : α → ℝ} (ha : ∀ p ∈ P, a p = 0) (k : ℕ) :
    incl P k a = 1 := by
  rw [incl,sum_eq_single (∅:Finset α)]
  · simp
  · intro S hS hs
    obtain ⟨p,hp⟩ := nonempty_iff_ne_empty.mpr hs
    rw [prod_eq_zero hp (ha p (deck_mem.mp hS |>.1 hp)),mul_zero]
  · intro h
    exact (h (deck_mem.mpr ⟨empty_subset _,by simp⟩)).elim

theorem bonferroni (P : Finset α) {a : α → ℝ} (h : ∀ p ∈ P, a p = 0 ∨ a p = 1) (k : ℕ) :
    |(∏ p ∈ P, (1-a p)) - incl P k a| ≤ layer P k a := by
  have hn : ∀ S ∈ edge P k, 0 ≤ ∏ p ∈ S, a p := by
    intro S hS
    apply prod_nonneg
    intro p hp
    rcases h p ((edge_mem.mp hS).1 hp) with hh|hh <;> simp [hh]
  by_cases ha : ∀ p ∈ P, a p = 0
  · rw [incl_empty_hits P ha,prod_congr rfl (g:=fun _ => (1:ℝ))
      (fun p hp => by rw [ha p hp,sub_zero]),prod_const_one,sub_self,abs_zero]
    exact sum_nonneg hn
  push_neg at ha
  obtain ⟨p,hp,hp'⟩ := ha
  have he := (h p hp).resolve_left hp'
  have hh : incl P k a = (-1:ℝ)^k * layer (P.erase p) k a := by
    simpa only [insert_erase hp] using incl_cancel (not_mem_erase p P) he k
  have hs : edge (P.erase p) k ⊆ edge P k := by
    intro S hS
    obtain ⟨hu,hv⟩ := edge_mem.mp hS
    exact edge_mem.mpr ⟨Subset.trans hu (erase_subset _ _),hv⟩
  rw [prod_eq_zero hp (show 1-a p = 0 by rw [he,sub_self]),hh,zero_sub,abs_neg,abs_mul,
    abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (show 0 ≤ layer (P.erase p) k a from sum_nonneg fun S hS => hn S (hs hS))]
  exact sum_le_sum_of_subset_of_nonneg hs fun S hS _ => hn S hS

#print axioms bonferroni
end EHReflect.Short
