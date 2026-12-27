import EHReflect.ReducedCRT
import EHReflect.PreScale

/-! Large primes off the fixed discriminant distinguish all three
integer roots, in either orientation. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def obstruction (X : ℕ) := 2 * X * (X+2)
def eligible (X m : ℕ) := (large X (pre X)).filter fun p => ¬ p ∣ obstruction X ∧ ¬ p ∣ m

variable {X m p : ℕ} {U V : Finset ℕ} {o : Mode}

theorem eligible_mem :
    p ∈ eligible X m ↔ p ∈ large X (pre X) ∧ ¬ p ∣ obstruction X ∧ ¬ p ∣ m := by
  rw [eligible,mem_filter]

theorem generic (h : ¬ p ∣ obstruction X) : excluded X p = 2 := by
  have h₁ : X % p ≠ 0 := fun e => h (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) 2) (X+2))
  have h₂ : (X+2) % p ≠ 0 := fun e => h (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero e) (2*X))
  have h₃ : X % p ≠ (X+2) % p := by
    intro e
    have hd : p ∣ 2 := by
      simpa using (Nat.modEq_iff_dvd' (show X ≤ X+2 by omega)).mp e
    exact h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd X) (X+2))
  rw [excluded,roots,card_insert_of_not_mem (by simp [Ne.symm h₁,Ne.symm h₂] :
    0 ∉ ({X % p,(X+2) % p}:Finset ℕ)),card_insert_of_not_mem
    (by simpa using h₃ : X % p ∉ ({(X+2) % p}:Finset ℕ)),card_singleton]
  norm_num

theorem Mode.both_free (o : Mode) (h : ¬ p ∣ obstruction X) :
    o.yFree X p = 1 ∧ o.zFree X p = 1 := by
  have hh := (o.roots_count X p).symm.trans (generic h)
  rcases o.y_binary X p with h₁|h₁ <;> rcases o.z_binary X p with h₂|h₂ <;>
    constructor <;> linarith

theorem Mode.clean_of_eligible (o : Mode) (h : U ∪ V ⊆ eligible X m) (hd : Disjoint U V) :
    o.Clean X m U V where
  prime := fun _ e => prime_large _ _ _ (eligible_mem.mp (h e)).1
  apart := hd
  unit := fun _ e => (eligible_mem.mp (h e)).2.2
  y := fun _ e => (o.both_free (eligible_mem.mp (h (mem_union_left _ e))).2.1).1
  z := fun _ e => (o.both_free (eligible_mem.mp (h (mem_union_right _ e))).2.1).2

theorem eligible_below (X m : ℕ) : Disjoint (eligible X m) (Short.below (pre X)) :=
  disjoint_left.mpr fun _ he hs => (not_le_of_gt
    (large_mem.mp (eligible_mem.mp he).1).2.2) (below_mem.mp hs).2

theorem eligible_primes (X m : ℕ) : Primes (eligible X m) :=
  fun _ h => prime_large _ _ _ (eligible_mem.mp h).1

theorem clean_join {A B : Finset ℕ} (h : o.Clean X m U V) (h' : o.Clean X m A B)
    (he : Disjoint (U ∪ V) (A ∪ B)) :
    o.Clean X m (U ∪ A) (V ∪ B) := by
  have hh : (U ∪ A) ∪ (V ∪ B) = (U ∪ V) ∪ (A ∪ B) := by
    ext p
    simp only [mem_union]
    tauto
  constructor
  · rw [hh]
    exact fun p e => (mem_union.mp e).elim (h.prime p) (h'.prime p)
  · apply disjoint_left.mpr
    intro p hp hp'
    rcases mem_union.mp hp with hu|ha <;> rcases mem_union.mp hp' with hv|hb
    · exact disjoint_left.mp h.apart hu hv
    · exact disjoint_left.mp he (mem_union_left _ hu) (mem_union_right _ hb)
    · exact disjoint_left.mp he (mem_union_right _ hv) (mem_union_left _ ha)
    · exact disjoint_left.mp h'.apart ha hb
  · rw [hh]
    exact fun p e => (mem_union.mp e).elim (h.unit p) (h'.unit p)
  · exact fun p e => (mem_union.mp e).elim (h.y p) (h'.y p)
  · exact fun p e => (mem_union.mp e).elim (h.z p) (h'.z p)

#print axioms Mode.clean_of_eligible
#print axioms clean_join
end EHReflect.Arithmetic
