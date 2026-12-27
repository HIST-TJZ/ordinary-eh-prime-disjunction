import EHReflect.SlotMass
import EHReflect.JoinPack

/-! A single slot is the special case of a square where the second
subset is required to be empty by the coefficient. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

abbrev Slots := Finset ℕ × Finset ℕ

def slots (X : ℕ) : Pack Slots where
  idx := (primes X).powerset ×ˢ (primes X).powerset
  supp := fun z => z.1 ∪ z.2
  wt := fun z => inverse (z.1 ∪ z.2)
  ok := fun _ => True
  tag := fun z => [Short.val z.1,Short.val z.2]

def slotsCost (X : ℕ) := 3*(18*logOne X)^3

theorem slots_slow : Slow slotsCost :=
  (Slow.constant 3).mul (((Slow.constant 18).mul Slow.log).pow 3)

theorem slots_mem {X : ℕ} {z : Slots} :
    z ∈ (slots X).idx ↔ z.1 ⊆ primes X ∧ z.2 ⊆ primes X := by
  simp only [slots,mem_product,mem_powerset]

theorem slots_valid (X : ℕ) : (slots X).Valid X 2 where
  supports _ h := union_subset (slots_mem.mp h).1 (slots_mem.mp h).2
  exactWt _ _ _ := rfl
  encode := by
    intro z hz t ht e
    have h := val_inj (prime_large X (pre X))
    simp only [slots,List.cons.injEq,and_true] at e
    exact Prod.ext (h (mem_product.mp hz).1 (mem_product.mp ht).1 e.1)
      (h (mem_product.mp hz).2 (mem_product.mp ht).2 e.2)
  length _ _ := rfl
  divides z _ d hd := by
    simp only [slots,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact val_subset subset_union_left
    · exact val_subset subset_union_right

theorem slots_bound (X : ℕ) : (slots X).Bound X (slotsCost X) := by
  have hl := logOne_pos X
  constructor
  · intro z _
    simp only [slots,inverse]
    positivity
  · simp only [slots,sum_product]
    exact (double_le (P:=primes X) (Subset.refl _)).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ)≤3))
  · intro p hp
    simp only [slots,sum_product]
    change doubleSum (primes X) (fun S => if p ∈ S then inverse S else 0) ≤ _
    rw [double_hit hp,slotsCost]
    exact (mul_le_mul_of_nonneg_left (double_le (erase_subset p (primes X)))
      (by positivity : (0:ℝ) ≤ 3/(p:ℝ))).trans (le_of_eq (by ring))
  · simp only [slots,if_true,sum_const_zero,slotsCost]
    positivity

#print axioms slots_bound
#print axioms slots_valid
end EHReflect.Arithmetic.Pack
