import EHReflect.JoinPack

/-! A prime with the sentinel 1 for no extra prime. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

def foot (p : ℕ) : Finset ℕ := if p = 1 then ∅ else {p}

def point (D : Finset ℕ) : Pack ℕ where
  idx := D
  supp := foot
  wt := fun p => 1/(p:ℝ)
  ok := fun _ => True
  tag := fun p => [p]

variable {X p q : ℕ} {D : Finset ℕ}

theorem foot_eq (hp : p ∈ primes X) : foot p = {p} :=
  if_neg (prime_large _ _ p hp).ne_one

@[simp] theorem foot_one : foot 1 = ∅ := if_pos rfl

@[simp] theorem foot_val (p : ℕ) : Short.val (foot p) = p := by
  by_cases h : p = 1 <;> simp [foot,h,Short.val]

theorem foot_mem (hp : p ∈ primes X) : p ∈ foot q ↔ p = q := by
  by_cases h : q = 1
  · simp [h,(prime_large _ _ p hp).ne_one]
  · simp [foot,h]

theorem point_valid (h : D ⊆ insert 1 (primes X)) : (point D).Valid X 1 where
  supports p hp := by
    rcases mem_insert.mp (h hp) with rfl|he
    · simp [point]
    · simp [point,foot_eq he,he]
  exactWt _ _ _ := by simp only [point,foot_val]
  encode := by intro p _ q _ he; simpa only [point,List.cons.injEq,and_true] using he
  length _ _ := rfl
  divides p _ d hd := by
    simp only [point,List.mem_singleton] at hd
    rw [hd]
    simp [point]

theorem point_bound (h : D ⊆ insert 1 (primes X)) : (point D).Bound X (1+logOne X) := by
  have hl := logOne_pos X
  have hs := sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ))
    h (fun _ _ _ => by positivity)
  have hh : 1 ∉ primes X := fun he => (prime_large _ _ 1 he).ne_one rfl
  rw [sum_insert hh,Nat.cast_one,div_one] at hs
  constructor
  · intro i _
    simp only [point]
    positivity
  · exact hs.trans (add_le_add le_rfl (prime_recip X))
  · intro p hp
    simp only [point,foot_mem hp]
    rw [sum_ite_eq]
    split
    · exact le_mul_of_one_le_left (by positivity) (by linarith)
    · positivity
  · simp only [point,if_true,sum_const_zero]
    positivity

#print axioms point_valid
#print axioms point_bound
end EHReflect.Arithmetic.Pack
