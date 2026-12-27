import EHReflect.Factors
import EHReflect.RowEnd
import Mathlib.Data.List.Permutation

/-! Ordered lists of the genuine prime divisors. A positive fallback
is used only to give a total function on arbitrary, unused row indices. -/
noncomputable section
namespace EHReflect.Arithmetic
open Limit Filter Topology Set Finset

def orders (n : ℕ) : Finset (List ℕ) := n.primeFactors.toList.permutations.toFinset
def digit (L : ℝ) (p : ℕ) := if 0 < part L p then part L p else 1
def digits (L : ℝ) (t : List ℕ) : Parts := t.map (digit L)
def word (L : ℝ) (t : List ℕ) : Interior :=
  ⟨digits L t,by
    intro x hx
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
    unfold digit
    split <;> first | assumption | exact zero_lt_one⟩

@[simp] theorem word_val (L : ℝ) (t : List ℕ) : (word L t).val = digits L t := rfl
@[simp] theorem digits_length (L : ℝ) (t : List ℕ) : (digits L t).length = t.length :=
  List.length_map _
theorem digits_pos (L : ℝ) (t : List ℕ) : posList (digits L t) := (word L t).property
theorem digits_prod (L : ℝ) (t : List ℕ) : 0 < (digits L t).prod :=
  Moments.pos_product (digits_pos _ _)

variable {n p : ℕ} {t : List ℕ} {L : ℝ}

theorem digit_eq (hL : 0 < L) (hp : p.Prime) : digit L p = part L p := by
  have ht : 0 < part L p := div_pos (Real.log_pos (by exact_mod_cast hp.one_lt)) hL
  exact if_pos ht

theorem orders_mem : t ∈ orders n ↔ t.Perm n.primeFactors.toList := by
  rw [orders,List.mem_toFinset,List.mem_permutations]

theorem orders_card (n : ℕ) : (orders n).card = n.primeFactors.card.factorial := by
  rw [orders,List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
    List.length_permutations,Finset.length_toList]

theorem orders_pos (n : ℕ) : (0:ℝ) < (orders n).card := by
  rw [orders_card]
  positivity

theorem orders_length (ht : t ∈ orders n) : t.length = n.primeFactors.card :=
  (orders_mem.mp ht).length_eq.trans (Finset.length_toList _)

theorem orders_prime (ht : t ∈ orders n) (hp : p ∈ t) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp ((orders_mem.mp ht).mem_iff.mp hp))

theorem digits_eq (hL : 0 < L) (ht : t ∈ orders n) : digits L t = t.map (part L) :=
  List.map_congr_left fun _ h => digit_eq hL (orders_prime ht h)

theorem digits_perm (hL : 0 < L) (ht : t ∈ orders n) : (digits L t).Perm (parts L n) := by
  rw [digits_eq hL ht]
  exact (orders_mem.mp ht).map _

theorem digits_sum (hL : 0 < L) (ht : t ∈ orders n) (hn : Squarefree n) :
    (digits L t).sum = part L n := (digits_perm hL ht).sum_eq.trans (parts_sum L hn)

theorem orders_one (ht : t ∈ orders n) (hn : Squarefree n) :
    t.length = 1 ↔ n.Prime := by rw [orders_length ht,squarefree_rank_one hn]

theorem digits_one (hL : 0 < L) (ht : t ∈ orders n) (hn : Squarefree n) (hp : t.length = 1) :
    digits L t = [part L n] := by
  have h := digits_sum hL ht hn
  obtain ⟨x,hx⟩ := List.length_eq_one_iff.mp ((digits_length L t).trans hp)
  rw [hx] at h ⊢
  simp only [List.sum_singleton] at h
  rw [h]

theorem order_prod (ht : t ∈ orders n) (hn : Squarefree n) :
    t.prod = n := by
  rw [(orders_mem.mp ht).prod_eq,Finset.prod_toList,Nat.prod_primeFactors_of_squarefree hn]

#print axioms orders_card
#print axioms digits_perm
#print axioms order_prod
end EHReflect.Arithmetic
