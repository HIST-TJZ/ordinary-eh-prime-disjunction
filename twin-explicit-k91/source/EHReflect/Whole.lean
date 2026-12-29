import EHReflect.MatchTest
import EHReflect.BoardScale

/-! The same concrete board will be used in every orientation and at
every rank. The exceptional support has an explicit prime witness. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

def tainted (X t : ℕ) := ∃ p ∈ primes X, p ∣ t ∧ (p*p ∣ t ∨ p ∣ obstruction X)
def rejected (X n : ℕ) := tainted X n ∨ tainted X (X-n) ∨ tainted X (X+2-n)

structure Whole (X n : ℕ) : Prop where
  ge : 36 ≤ X
  multi : GoodBase (X)
  central : Central X n
  small : passSmall X n
  clean : ¬ rejected X n

variable {X n m p : ℕ}

theorem normal_range (hX : 36 ≤ X) (hn : Central X n) :
    n ∈ Icc 1 X ∧ X-n ∈ Icc 1 X ∧ X+2-n ∈ Icc 1 X := by
  simp only [mem_Icc]
  unfold Central at hn
  omega

theorem clears_large (hn : n ∈ Icc 1 X) (h : clearSmall X n) (hp : p.Prime) (hd : p ∣ n) :
    p ∈ primes X := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hn
  exact large_mem.mpr ⟨hp,(Nat.le_of_dvd h₁ hd).trans h₂,
    lt_of_not_ge fun he => h p (below_mem.mpr ⟨hp,he⟩) hd⟩

theorem squarefree_clean (hn : n ∈ Icc 1 X) (h : clearSmall X n) (ht : ¬ tainted X n) :
    Squarefree n := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp he
  have hd : p ∣ n := (dvd_mul_right p p).trans he
  exact ht ⟨p,clears_large hn h hp hd,hd,Or.inl he⟩

theorem Whole.range (h : Whole X n) :
    n ∈ Icc 1 X ∧ X-n ∈ Icc 1 X ∧ X+2-n ∈ Icc 1 X :=
  normal_range h.ge h.central

theorem Whole.valid (h : Whole X n) : Valid X n where
  large := by have := h.ge; omega
  central := h.central
  base := squarefree_clean h.range.1 h.small.1 fun e => h.clean (Or.inl e)
  sides := by
    intro s
    cases s
    · exact squarefree_clean h.range.2.1 h.small.2.1 fun e => h.clean (Or.inr (Or.inl e))
    · exact squarefree_clean h.range.2.2 h.small.2.2 fun e => h.clean (Or.inr (Or.inr e))

def board (X : ℕ) : Board where
  X := X
  domain := (Icc 1 X).filter (Whole X)
  scale := if GoodBase (X) then 3*(factor X)^2 / ((X:ℝ)*smallProduct X) else 0
  valid := fun _ h => (mem_filter.mp h).2.valid
  nn := by
    split
    · rename_i h
      have := small_pos h
      positivity
    · exact le_rfl

@[simp] theorem board_X (X : ℕ) : (board X).X = X := rfl
@[simp] theorem board_L (X : ℕ) : (board X).L = Real.log X := rfl
@[simp] theorem board_mem : n ∈ (board X).domain ↔ Whole X n :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.range.1,h⟩⟩

theorem board_scale (h : GoodBase (X)) :
    (board X).scale = 3*(factor X)^2 / ((X:ℝ)*smallProduct X) := if_pos h

#print axioms Whole.valid
#print axioms board_mem
end EHReflect.Arithmetic
