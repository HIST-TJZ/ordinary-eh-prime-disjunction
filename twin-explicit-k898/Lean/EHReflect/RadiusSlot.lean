import EHReflect.RadiusMark

/-! Lower one exponent if possible. When it is zero the cutoff gives a bounded coefficient. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

def slot : Word → ℕ → ℕ
  | [], _ => 0
  | i::_, 0 => i
  | _::u, j+1 => slot u j

def eraseOne : Word → ℕ → Word
  | [], _ => []
  | i::u, 0 => (i-1)::u
  | i::u, j+1 => i::eraseOne u j

def chip (D i : ℕ) : ℝ := if i = 0 then D else 1/(i:ℝ)

theorem chip_nn (D i : ℕ) : 0 ≤ chip D i := by
  rw [chip]
  split <;> positivity

variable {u : Word} {D n i : ℕ}

theorem erase_len (u : Word) (i : ℕ) : (eraseOne u i).length = u.length := by
  induction u generalizing i with
  | nil => rfl
  | cons a u ih => cases i <;> simp [eraseOne,ih]

theorem erase_grade (u : Word) (i : ℕ) :
    grade (eraseOne u i) + (if slot u i = 0 then 0 else 1) = grade u := by
  induction u generalizing i with
  | nil => simp [grade,eraseOne,slot]
  | cons a u ih =>
    cases i with
    | zero =>
      simp only [grade,eraseOne,slot,List.length_cons,List.sum_cons]
      split <;> omega
    | succ i =>
      specialize ih i
      simp only [grade,eraseOne,slot,List.length_cons,List.sum_cons] at ih ⊢
      omega

theorem slots (u : Word) :
    (∑ i ∈ range u.length, 1/((slot u i:ℝ)+1)) = reciprocal (higher u) := by
  induction u with
  | nil => simp [higher,reciprocal]
  | cons a u ih =>
    rw [List.length_cons,sum_range_succ',show higher (a::u)=(a+1)::higher u by rfl,
      reciprocal,Nat.cast_add,Nat.cast_one]
    simp only [slot,ih]
    rw [add_comm]

def inverseAt (D : ℕ) (x : ℝ) := 1/max (1/(D:ℝ)) x
def radius (D : ℕ) (t : Parts) := inverseAt D (least t)

theorem rad_cont (h : 0 < D) : Continuous (radius D) := by
  unfold radius inverseAt
  exact continuous_const.div (continuous_const.max least_cont) (fun _ =>
    (lt_of_lt_of_le (by positivity : (0:ℝ)<1/D) (le_max_left _ _)).ne')

theorem rad_nn (t : Parts) : 0 ≤ radius D t := by
  unfold radius inverseAt
  exact div_nonneg zero_le_one ((by positivity : (0:ℝ)≤1/D).trans (le_max_left _ _))

theorem rad_le (hd : 0 < D) (t : Parts) : radius D t ≤ D :=
  (one_div_le_one_div_of_le (by positivity : (0:ℝ)<1/D) (le_max_left _ (least t))).trans_eq
    (by rw [one_div_one_div])

theorem least_mem {t : Parts} (ht : inBox t) (hl : 0 < t.length) : least t ∈ t := by
  induction t with
  | nil => simp at hl
  | cons x t ih =>
    rw [least]
    rcases le_total x (least t) with he|he
    · rw [min_eq_left he];exact List.mem_cons_self
    · rw [min_eq_right he]
      by_cases h : 0 < t.length
      · exact List.mem_cons_of_mem _ (ih ht.tail h)
      have hz := List.length_eq_zero_iff.mp (by omega : t.length=0)
      subst t
      have h₁ := (ht x List.mem_cons_self).2
      have h₂ : 1 ≤ x := he
      rw [least,le_antisymm h₂ h₁]
      exact List.mem_cons_self

#print axioms chip_nn
#print axioms erase_len
#print axioms erase_grade
#print axioms slots
#print axioms rad_cont
#print axioms rad_nn
#print axioms rad_le
#print axioms least_mem

end EHReflect.Resolution.Radius
