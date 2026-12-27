import EHReflect.FractionRect
import Mathlib.Algebra.BigOperators.Intervals

/-! A finite diagonal of coefficients and its two integrated rows. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def fold (n : ℕ) (f : ℕ → ℕ → ℝ) := ∑ i ∈ range (n+1), f i (n-i)

theorem fold_congr {n : ℕ} {f g : ℕ → ℕ → ℝ}
    (h : ∀ i j, i+j=n → f i j=g i j) : fold n f = fold n g := by
  apply sum_congr rfl
  intro i hi
  exact h _ _ (Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem fold_rev (n : ℕ) (f : ℕ → ℕ → ℝ) : fold n f = fold n (fun i j => f j i) := by
  unfold fold
  rw [← sum_range_reflect (fun i => f i (n-i))]
  apply sum_congr rfl
  intro i hi
  rw [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.le_of_lt_succ (mem_range.mp hi))]

theorem fold_x (n : ℕ) (f : ℕ → ℕ → ℝ) :
    fold (n+1) f = f 0 (n+1) + fold n (fun i j => f (i+1) j) := by
  unfold fold
  rw [sum_range_succ',add_comm]
  simp only [Nat.succ_sub_succ_eq_sub,Nat.sub_zero]

theorem fold_y (n : ℕ) (f : ℕ → ℕ → ℝ) :
    fold (n+1) f = f (n+1) 0 + fold n (fun i j => f i (j+1)) := by
  rw [fold_rev,fold_x,fold_rev n]

theorem fold_add (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    fold n (fun i j => f i j + g i j) = fold n f + fold n g := sum_add_distrib

theorem fold_sub (n : ℕ) (f g : ℕ → ℕ → ℝ) :
    fold n (fun i j => f i j - g i j) = fold n f - fold n g := sum_sub_distrib

theorem fold_mul (n : ℕ) (c : ℝ) (f : ℕ → ℕ → ℝ) :
    c * fold n f = fold n (fun i j => c*f i j) := mul_sum _ _ _

theorem triangleSum (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range n, fold k f) = ∑ i ∈ range n, ∑ j ∈ range (n-i), f i j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ (fun i => ∑ j ∈ range (n+1-i), f i j)]
    have h : (∑ i ∈ range n, ∑ j ∈ range (n+1-i), f i j) =
        ∑ i ∈ range n, ((∑ j ∈ range (n-i), f i j) + f i (n-i)) := by
      apply sum_congr rfl
      intro i hi
      have := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,sum_range_succ]
    rw [h,sum_add_distrib,fold,sum_range_succ]
    simp only [Nat.sub_self,Nat.add_sub_cancel_left,sum_range_one]
    ring

theorem rowY (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range n, fold k f) =
      fold (n+1) (fun i j => ∑ l ∈ range (j-1), f i l) := by
  rw [triangleSum,fold,sum_range_succ,sum_range_succ]
  simp only [Nat.sub_self,Nat.add_sub_cancel_left,Nat.zero_sub,Nat.sub_self,
    range_zero,sum_empty,add_zero]
  apply sum_congr rfl
  intro i hi
  rw [show n+1-i-1=n-i by omega]

theorem rowX (n : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ k ∈ range n, fold k f) =
      fold (n+1) (fun i j => ∑ l ∈ range (i-1), f l j) := by
  have hh := sum_congr (rfl : range n=range n) fun k _ => fold_rev k f
  rw [hh,rowY,fold_rev]

#print axioms fold_rev
#print axioms fold_x
#print axioms fold_y
#print axioms triangleSum
#print axioms rowX
#print axioms rowY
end EHReflect.Fractional
