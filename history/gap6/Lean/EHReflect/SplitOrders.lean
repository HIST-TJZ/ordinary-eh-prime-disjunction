import EHReflect.PrimeOrders
import Mathlib.Data.Finset.Sigma

/-! The residual factors occur first. The marked prefix is the ordered
tail of the word, and is counted exactly once for each ordering. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset

variable {n m s : ℕ} {t : List ℕ}

theorem in_orders (hn : Squarefree n) (hp : ∀ p ∈ t, Nat.Prime p) (he : t.prod = n) :
    t ∈ orders n := by
  apply orders_mem.mpr
  exact (Nat.primeFactorsList_unique he hp).trans (Nat.primeFactorsList_unique
    ((Finset.prod_toList _).trans (Nat.prod_primeFactors_of_squarefree hn))
    (fun _ h => Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp h))).symm

abbrev Chunk := Σ _ : ℕ, (List ℕ × List ℕ)
def chunks (n s : ℕ) : Finset Chunk := n.divisors.sigma fun m =>
  orders m ×ˢ ((orders (n/m)).filter fun a => a.length = s)

def splitAt (s : ℕ) (t : List ℕ) : Chunk := ⟨(t.drop s).prod,t.drop s,t.take s⟩
def glue (x : Chunk) : List ℕ := x.2.2 ++ x.2.1

theorem in_chunks {x : Chunk} : x ∈ chunks n s ↔ x.1 ∣ n ∧ n ≠ 0 ∧
    x.2.1 ∈ orders x.1 ∧ x.2.2 ∈ orders (n/x.1) ∧ x.2.2.length = s := by
  simp only [chunks,mem_sigma,mem_product,mem_filter,Nat.mem_divisors,and_assoc]

theorem splitAt_mem (hn : Squarefree n) (ht : t ∈ orders n) (hs : s ≤ t.length) :
    splitAt s t ∈ chunks n s := by
  have he := (List.prod_take_mul_prod_drop t s).trans (order_prod ht hn)
  have hd : (t.drop s).prod ∣ n := he ▸ dvd_mul_left _ _
  have hp := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn.ne_zero)
  rw [in_chunks]
  refine ⟨hd,hn.ne_zero,in_orders (hn.squarefree_of_dvd hd)
    (fun _ h => orders_prime ht (List.drop_subset _ _ h)) rfl,
    in_orders (hn.squarefree_of_dvd (Nat.div_dvd_of_dvd hd))
    (fun _ h => orders_prime ht (List.take_subset _ _ h)) ?_,?_⟩
  · exact (Nat.div_eq_of_eq_mul_left hp he.symm).symm
  · exact List.length_take.trans (min_eq_left hs)

theorem glue_mem (hn : Squarefree n) {x : Chunk} (hx : x ∈ chunks n s) :
    glue x ∈ orders n ∧ s ≤ (glue x).length := by
  obtain ⟨hd,_,ha,hb,hl⟩ := in_chunks.mp hx
  constructor
  · apply in_orders hn
    · intro p hp
      exact (List.mem_append.mp hp).elim (orders_prime hb) (orders_prime ha)
    · rw [glue,List.prod_append,order_prod hb (hn.squarefree_of_dvd (Nat.div_dvd_of_dvd hd)),
        order_prod ha (hn.squarefree_of_dvd hd),Nat.div_mul_cancel hd]
  · simp only [glue,List.length_append,hl,Nat.le_add_right]

theorem splitAt_glue (hn : Squarefree n) {x : Chunk} (hx : x ∈ chunks n s) :
    splitAt s (glue x) = x := by
  obtain ⟨hd,_,ha,_,hl⟩ := in_chunks.mp hx
  simp only [splitAt,glue,← hl,List.drop_left,List.take_left,order_prod ha (hn.squarefree_of_dvd hd)]

theorem sum_chunks (hn : Squarefree n) (s : ℕ) (g : List ℕ → ℝ) :
    ∑ t ∈ (orders n).filter (fun t => s ≤ t.length), g t =
      ∑ m ∈ n.divisors, ∑ l ∈ orders m,
        ∑ a ∈ (orders (n/m)).filter (fun a => a.length = s), g (a ++ l) := by
  have hh : ∑ t ∈ (orders n).filter (fun t => s ≤ t.length), g t =
      ∑ x ∈ chunks n s, g (glue x) := by
    refine sum_bij' (fun t _ => splitAt s t) (fun x _ => glue x)
      (fun _ ht => splitAt_mem hn (mem_filter.mp ht).1 (mem_filter.mp ht).2)
      (fun _ hx => mem_filter.mpr (glue_mem hn hx))
      (fun _ _ => List.take_append_drop _ _) (fun _ hx => splitAt_glue hn hx) ?_
    intro t _
    change g t = g (t.take s ++ t.drop s)
    rw [List.take_append_drop]
  rw [hh,chunks,Finset.sum_sigma]
  simp only [Finset.sum_product,glue]

#print axioms sum_chunks
end EHReflect.Arithmetic
