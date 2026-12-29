import EHReflect.LeibnizRule
import Mathlib.Tactic.FieldSimp

/-! Use the denominator bound only once per new derivative. Previously computed bounds occur linearly. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology Set

variable {A B C : ℕ → ℝ} {f g p : ℝ → ℝ} {n : ℕ}

theorem divideStep (hf : HasTower f) (hg : HasTower g)
    (he : (fun x => f x*g x) = p)
    (h₀ : ∀ x, f x ≠ 0) (h₁ : ∀ x, |(f x)⁻¹| ≤ 9)
    (hA : ∀ i x, |D i f x| ≤ A i) (hC : ∀ i x, |D i p x| ≤ C i)
    (hB : ∀ i < n, ∀ x, |D i g x| ≤ B i)
    (ht : (C n + tail A B n 0)*9 ≤ B n) (x : ℝ) :
    |D n g x| ≤ B n := by
  have h := leadingD hf hg n x
  rw [he] at h
  have hr : D n g x = (D n p x-tail (sequence f x) (sequence g x) n 0)*(f x)⁻¹ := by
    rw [h,add_sub_cancel_right,mul_comm (f x),mul_assoc,mul_inv_cancel₀ (h₀ x),mul_one]
  have hz := tailBound (n:=n) (j:=0) (f:=sequence f x) (g:=sequence g x)
    (A:=A) (B:=B) (fun i => hA i x) (fun i hi => hB i (by simpa using hi) x)
  have hu := (abs_sub (D n p x) _).trans (add_le_add (hC n x) hz)
  rw [hr,abs_mul]
  exact (mul_le_mul hu (h₁ x) (abs_nonneg _) ((abs_nonneg _).trans hu)).trans ht

#print axioms divideStep

end EHReflect.Resolution.Leibniz
