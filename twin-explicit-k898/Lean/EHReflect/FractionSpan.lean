import EHReflect.FractionTerms
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A polynomial filtration adapted to the factorial monomials, and uniform approximation. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

open Polynomial

inductive Span (n : ℕ) : (ℝ → ℝ) → Prop where
  | zero : Span n (fun _ => 0)
  | single (i : ℕ) (hi : i<n) : Span n (term i)
  | add {p q : ℝ → ℝ} : Span n p → Span n q → Span n (fun x => p x + q x)
  | scale (a : ℝ) {p : ℝ → ℝ} : Span n p → Span n (fun x => a*p x)

variable {m n : ℕ} {p : ℝ → ℝ}

theorem Span.cont (h : Span n p) : Continuous p := by
  induction h with
  | zero => exact continuous_const
  | single i _ => exact termCont i
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale _ _ ih => exact continuous_const.mul ih

theorem Span.mono (h : Span n p) (hl : n ≤ m) : Span m p := by
  induction h with
  | zero => exact .zero
  | single i hi => exact .single i (lt_of_lt_of_le hi hl)
  | add _ _ h₁ h₂ => exact .add h₁ h₂
  | scale a _ ih => exact .scale a ih

theorem Span.zero_eq (h : Span 0 p) : p = fun _ => 0 := by
  induction h with
  | zero => rfl
  | single i hi => omega
  | add _ _ h₁ h₂ => simp [h₁,h₂]
  | scale _ _ ih => simp [ih]

theorem Span.sum {F : ℕ → ℝ → ℝ} (h : ∀ i < m, Span n (F i)) :
    Span n (fun x => ∑ i ∈ range m, F i x) := by
  induction m with
  | zero => simpa only [range_zero,sum_empty] using (Span.zero (n:=n))
  | succ m ih =>
    simp_rw [sum_range_succ]
    exact .add (ih fun i hi => h i (by omega)) (h m (by omega))

theorem inSpan (P : ℝ[X]) : ∃ n, Span n (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨max a b,?_⟩
    simp_rw [Polynomial.eval_add]
    exact .add (ha.mono (le_max_left _ _)) (hb.mono (le_max_right _ _))
  | monomial n a =>
    refine ⟨n+1,?_⟩
    have hv : (fun x => (Polynomial.monomial n a).eval x) =
        fun x => (a*(n.factorial:ℝ))*term n x := by
      funext x
      rw [Polynomial.eval_monomial,term]
      field_simp
      ring
    rw [hv]
    exact .scale _ (.single n (by omega))

theorem approximate {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    ∃ n p, Span n p ∧ ∀ x ∈ Icc 0 s, |p x - g x| ≤ ε := by
  obtain ⟨P,hP⟩ := exists_polynomial_near_of_continuousOn 0 s g hg.continuousOn ε hε
  obtain ⟨n,h⟩ := inSpan P
  exact ⟨n,_,h,fun x hx => (hP x hx).le⟩

#print axioms Span.cont
#print axioms Span.mono
#print axioms Span.zero_eq
#print axioms Span.sum
#print axioms inSpan
#print axioms approximate
end EHReflect.Fractional
