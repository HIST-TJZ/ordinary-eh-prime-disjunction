import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
noncomputable section
namespace TwinReflection
open Finset
def roots (X p : ℕ) : Finset ℕ := {0, X % p, (X+2) % p}
def excluded (X p : ℕ) : ℝ := ((roots X p).card:ℝ) - 1
def risk (X p : ℕ) := excluded X p / ((p:ℝ)-1)

theorem small_roots {X p : ℕ} (h : 6 ∣ X) (hp : p.Prime) (hl : p < 5) :
    excluded X p = if p = 2 then 0 else 1 := by
  obtain ⟨k,rfl⟩ := h
  have ht := hp.two_le
  have hf : p ≠ 4 := by intro e; exact (by decide : ¬Nat.Prime 4) (e ▸ hp)
  rcases (show p = 2 ∨ p = 3 by omega) with h|h
  · subst p
    have ha : (6*k)%2 = 0 := by omega
    have hb : (6*k+2)%2 = 0 := by omega
    norm_num [excluded,roots,ha,hb]
  · subst p
    have ha : (6*k)%3 = 0 := by omega
    have hb : (6*k+2)%3 = 2 := by omega
    norm_num [excluded,roots,ha,hb]

theorem small_risk {X p : ℕ} (h : 6 ∣ X) (hp : p.Prime) (hl : p < 5) :
    0 < 1-risk X p ∧ (1-risk X p)⁻¹ ≤ 1+5/(p:ℝ) ∧ 1+2*risk X p ≤ 1+5/(p:ℝ) := by
  have h4 : p ≠ 4 := by intro e; exact (by decide : ¬Nat.Prime 4) (e ▸ hp)
  rcases (show p = 2 ∨ p = 3 by have := hp.two_le; omega) with h2|h3
  · subst p
    norm_num [risk,small_roots h hp hl]
  · subst p
    norm_num [risk,small_roots h hp hl]

theorem p3_norm {X : ℕ} (h : 6 ∣ X) : 1-risk X 3 = (1:ℝ)/2 := by
  norm_num [risk,small_roots h (by decide : Nat.Prime 3) (by decide : 3 < 5)]

def same (a b : Bool) : ℝ := if a = b then 1 else 0
theorem triangle (a b c : Bool) : (1:ℝ) ≤ same a b + same b c + same c a := by
  cases a <;> cases b <;> cases c <;> norm_num [same]

theorem weighted_triangle {ι : Type} (s : Finset ι) (w : ι → ℝ)
    (a b c : ι → Bool) (hn : ∀ x ∈ s, 0 ≤ w x) :
    (∑ x ∈ s, w x) ≤ (∑ x ∈ s, w x * same (a x) (b x)) +
      (∑ x ∈ s, w x * same (b x) (c x)) + (∑ x ∈ s, w x * same (c x) (a x)) := by
  calc
    (∑ x ∈ s, w x) = ∑ x ∈ s, w x * 1 := by simp
    _ ≤ ∑ x ∈ s, w x * (same (a x) (b x) + same (b x) (c x) + same (c x) (a x)) :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (triangle (a x) (b x) (c x)) (hn x hx)
    _ = _ := by simp only [mul_add, sum_add_distrib]

#print axioms small_roots
#print axioms small_risk
#print axioms p3_norm
#print axioms weighted_triangle
end TwinReflection
