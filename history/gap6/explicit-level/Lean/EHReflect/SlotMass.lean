import EHReflect.Packs

/-! Each prime in a union has exactly three nonempty occurrence
patterns in the two slots of a square. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset

def doubleSum (P : Finset ℕ) (f : Finset ℕ → ℝ) :=
  ∑ S ∈ P.powerset, ∑ T ∈ P.powerset, f (S ∪ T)

def inverse (S : Finset ℕ) := 1/(Short.val S:ℝ)

variable {P S : Finset ℕ} {p X : ℕ}

theorem double_insert (hp : p ∉ P) (f : Finset ℕ → ℝ) :
    doubleSum (insert p P) f =
      doubleSum P (fun S => f S + 3*f (insert p S)) := by
  rw [doubleSum,sum_powerset_insert hp,← sum_add_distrib,doubleSum]
  apply sum_congr rfl
  intro S _
  rw [sum_powerset_insert hp,sum_powerset_insert hp,← sum_add_distrib,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro T _
  simp only [insert_union,union_insert,insert_idem]
  ring

theorem inverse_insert (hp : p ∉ S) :
    inverse (insert p S) = 1/(p:ℝ)*inverse S := by
  rw [inverse,inverse,Short.val,prod_insert hp,Nat.cast_mul,div_mul_div_comm,one_mul]
  rfl

theorem double_inv (P : Finset ℕ) :
    doubleSum P inverse = ∏ p ∈ P, (1+3/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [doubleSum,inverse,Short.val]
  | @insert p P hp ih =>
    rw [double_insert hp,prod_insert hp,← ih,doubleSum,doubleSum,mul_sum]
    apply sum_congr rfl
    intro S hs
    rw [mul_sum]
    apply sum_congr rfl
    intro T ht
    have h : p ∉ S ∪ T := fun e => hp (union_subset (mem_powerset.mp hs) (mem_powerset.mp ht) e)
    rw [inverse_insert h]
    ring

theorem double_hit (hp : p ∈ P) :
    doubleSum P (fun S => if p ∈ S then inverse S else 0) =
      3/(p:ℝ)*doubleSum (P.erase p) inverse := by
  have hh := double_insert (show p ∉ P.erase p by simp) (fun S => if p ∈ S then inverse S else 0)
  rw [insert_erase hp] at hh
  rw [hh,doubleSum,doubleSum,mul_sum]
  apply sum_congr rfl
  intro S hs
  rw [mul_sum]
  apply sum_congr rfl
  intro T ht
  have h : p ∉ S ∪ T := fun e => (show p ∉ P.erase p by simp)
    (union_subset (mem_powerset.mp hs) (mem_powerset.mp ht) e)
  rw [if_neg h,if_pos (mem_insert_self _ _),inverse_insert h]
  ring

theorem double_le (hs : P ⊆ primes X) :
    doubleSum P inverse ≤ (18*logOne X)^3 := by
  rw [double_inv]
  simpa only [Nat.cast_ofNat] using euler_power (primes_mono (prime_large _ _) hs)
    (fun _ h => (large_mem.mp (hs h)).2.1) 3

#print axioms double_hit
#print axioms double_le
end EHReflect.Arithmetic.Pack
