import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-! Pascal recursion for the product derivative, with the highest derivative of the second input separated. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology Set

def row (f g : ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0,i,j => f i*g j
  | n+1,i,j => row f g n (i+1) j + row f g n i (j+1)

def tail (f g : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0,_ => 0
  | n+1,j => row f g n 1 j + tail f g n (j+1)

theorem leading (f g : ℕ → ℝ) (n j : ℕ) :
    row f g n 0 j = f 0*g (j+n) + tail f g n j := by
  induction n generalizing j with
  | zero => simp [row,tail]
  | succ n ih =>
    rw [row,tail,ih,show j+1+n=j+(n+1) by omega]
    ring

variable {f g A B : ℕ → ℝ} {n i j : ℕ}

theorem rowBound (hf : ∀ k, |f k| ≤ A k) (hg : ∀ k ≤ j+n, |g k| ≤ B k) :
    |row f g n i j| ≤ row A B n i j := by
  induction n generalizing i j with
  | zero =>
    rw [row,row,abs_mul]
    exact mul_le_mul (hf i) (hg j le_rfl) (abs_nonneg _) ((abs_nonneg _).trans (hf i))
  | succ n ih =>
    rw [row,row]
    refine (abs_add_le _ _).trans (add_le_add (ih ?_) (ih ?_)) <;>
      exact fun k hk => hg k (by omega)

theorem tailBound (hf : ∀ k, |f k| ≤ A k) (hg : ∀ k < j+n, |g k| ≤ B k) :
    |tail f g n j| ≤ tail A B n j := by
  induction n generalizing j with
  | zero => simp [tail]
  | succ n ih =>
    rw [tail,tail]
    exact (abs_add_le _ _).trans (add_le_add
      (rowBound hf (fun k hk => hg k (by omega))) (ih (fun k hk => hg k (by omega))))

#print axioms leading
#print axioms rowBound
#print axioms tailBound

end EHReflect.Resolution.Leibniz
