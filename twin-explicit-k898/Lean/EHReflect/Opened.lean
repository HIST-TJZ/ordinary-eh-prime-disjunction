import EHReflect.Slots
import EHReflect.WordPack
import EHReflect.Dispatch

/-! The exact set of indices needed for all applications. One
additional marked prime (or 1) can be placed in either column. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack

namespace Opened

abbrev Data := List ℕ × ℕ × Slots × Slots
def total (z : Slots) := z.1 ∪ z.2

def expansion (X k : ℕ) (K : Finset ℕ) : Pack Data :=
  (forward X k).times ((point K).times ((slots X).times (slots X)))

def firstSet (side : Bool) (z : Data) :=
  z.1.toFinset ∪ ((if side then foot z.2.1 else ∅) ∪ total z.2.2.1)

def lastSet (side : Bool) (z : Data) :=
  (if side then ∅ else foot z.2.1) ∪ total z.2.2.2

def totalCost (k X : ℕ) := combine X (forwardCost X k)
  (combine X (1+logOne X) (combine X (slotsCost X) (slotsCost X)))

theorem total_slow (k : ℕ) : Slow (totalCost k) :=
  combine_slow (forward_slow k) (combine_slow ((Slow.constant 1).plus Slow.log)
    (combine_slow slots_slow slots_slow))

variable {X m k : ℕ} {K : Finset ℕ} {z : Data}

theorem expansion_valid (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    (expansion X k K).Valid X (k+5) :=
  (forward_properties X k).1.times ((point_valid hk).times ((slots_valid X).times (slots_valid X)))

theorem expansion_bound (hk : K ⊆ insert 1 (primes X)) (k : ℕ) :
    (expansion X k K).Bound X (totalCost k X) := by
  have v := slots_valid X
  have h := slots_bound X
  have e := forward_properties X k
  exact e.2.times e.1 ((point_bound hk).times (point_valid hk) (h.times v h))

theorem expansion_mem :
    z ∈ (expansion X k K).idx ↔ z.1 ∈ words (primes X) k ∧ z.2.1 ∈ K ∧
      z.2.2.1 ∈ (slots X).idx ∧ z.2.2.2 ∈ (slots X).idx := by
  simp only [expansion,times,mem_product,forward,point]

theorem expansion_ok :
    (expansion X k K).ok z ↔ z.1.Nodup ∧
    Disjoint (total z.2.2.1) (total z.2.2.2) ∧
    Disjoint (foot z.2.1) (total z.2.2.1 ∪ total z.2.2.2) ∧
    Disjoint z.1.toFinset (foot z.2.1 ∪ (total z.2.2.1 ∪ total z.2.2.2)) := by
  simp only [expansion,times,forward,point,slots,total,true_and,and_assoc]

theorem joint (X k : ℕ) (K : Finset ℕ) (side : Bool) (z : Data) :
    firstSet side z ∪ lastSet side z = (expansion X k K).supp z := by
  ext p
  cases side <;> simp [firstSet,lastSet,expansion,times,forward,point,slots,total]
  tauto

theorem assigned (X k m : ℕ) (K : Finset ℕ) (side : Bool) :
    (expansion X k K).Assign (firstSet side) (lastSet side) X m := by
  refine ⟨fun i _ => joint _ _ _ _ _,?_⟩
  intro z hz
  obtain ⟨_,hab,hp,hl⟩ := expansion_ok.mp (live_mem.mp hz).2.1
  simp only [disjoint_union_right] at hp hl
  cases side
  · simp only [firstSet,lastSet,Bool.false_eq_true,if_false,empty_union,
      disjoint_union_left,disjoint_union_right]
    exact ⟨⟨hl.1,hp.1.symm⟩,hl.2.2,hab⟩
  · simp only [firstSet,lastSet,if_true,empty_union,disjoint_union_left]
    exact ⟨hl.2.2,hp.2,hab⟩

#print axioms assigned
#print axioms expansion_bound
end Opened
end EHReflect.Arithmetic
