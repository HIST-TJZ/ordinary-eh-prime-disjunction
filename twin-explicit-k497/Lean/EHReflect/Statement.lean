import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
The exact global disjunction with Mathlib's predicate for primes.
EH uses the log-prime version with fixed levels 1 - 1/k, k ≥ 2.
There are no weights on the residue-class sums other than log p.
-/

noncomputable section

namespace EHReflect
open Filter Finset
open scoped Topology

def Goldbach (X : ℕ) : Prop := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = X
def GapTwo : Prop := ∀ X : ℕ, ∃ p : ℕ, X ≤ p ∧ p.Prime ∧ (p+2).Prime
abbrev GoodBase (X : ℕ) : Prop := X % 6 = 0 ∨ X % 6 = 4

def AdjacentGoldbach : Prop :=
  ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → GoodBase (X) → Goldbach X ∨ Goldbach (X+2)

def Central (X n : ℕ) : Prop := X ≤ 3*n ∧ 3*n ≤ 2*X

def HasPair (X n : ℕ) : Prop :=
  (n.Prime ∧ (X-n).Prime) ∨ (n.Prime ∧ (X+2-n).Prime) ∨
  ((X-n).Prime ∧ (X+2-n).Prime)

def Bad (X : ℕ) : Prop :=
  GoodBase (X) ∧ ∀ n : ℕ, Central X n → ¬ HasPair X n

def thetaAP (X q a : ℕ) : ℝ :=
  ∑ p ∈ range (X+1), if p.Prime ∧ p % q = a then Real.log p else 0

def err (X q a : ℕ) : ℝ :=
  if Nat.Coprime a q then |thetaAP X q a - (X:ℝ) / (Nat.totient q:ℝ)| else 0

def maxErr (X q : ℕ) : ℝ :=
  (range (q+1)).sup' (by exact ⟨0, by simp⟩) (fun a => if a < q then err X q a else 0)

def moduli (X k : ℕ) : Finset ℕ :=
  (Icc 1 X).filter fun q => q^k ≤ X^(k-1)

def EHAt (k : ℕ) : Prop :=
  ∀ D : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    (∑ q ∈ moduli X k, maxErr X q) * (Real.log X)^D ≤ C * X

def OrdinaryEH : Prop := ∀ k : ℕ, 2 ≤ k → EHAt k

theorem maxErr_nonneg (X q : ℕ) : 0 ≤ maxErr X q := by
  unfold maxErr
  apply le_trans _ (Finset.le_sup' _ (show q ∈ range (q+1) by simp))
  simp

theorem le_maxErr {X q a : ℕ} (ha : a < q) (hc : Nat.Coprime a q) :
    |thetaAP X q a - (X:ℝ) / (Nat.totient q:ℝ)| ≤ maxErr X q := by
  unfold maxErr
  apply le_trans _ (Finset.le_sup' _ (show a ∈ range (q+1) by simp; omega))
  rw [if_pos ha]
  unfold err
  rw [if_pos hc]

theorem admissible {X : ℕ} (h : GoodBase (X)) {q : ℕ} (hq : q.Prime) :
    ∃ r : ℕ, r < q ∧ r ≠ 0 ∧ r ≠ X % q ∧ r ≠ (X+2) % q := by
  unfold GoodBase at h
  have hge := hq.two_le
  have h4 : q ≠ 4 := by intro e; subst q; exact (by decide : ¬Nat.Prime 4) hq
  by_cases q2 : q = 2
  · subst q
    exact ⟨1, by decide, by decide, by omega, by omega⟩
  by_cases q3 : q = 3
  · subst q
    rcases h with h0|h4
    · exact ⟨1, by decide, by decide, by omega, by omega⟩
    · exact ⟨2, by decide, by decide, by omega, by omega⟩
  by_cases h₁ : 1 ≠ X%q ∧ 1 ≠ (X+2)%q
  · exact ⟨1, by omega, by decide, h₁⟩
  by_cases h₂ : 2 ≠ X%q ∧ 2 ≠ (X+2)%q
  · exact ⟨2, by omega, by decide, h₂⟩
  exact ⟨3, by omega, by decide, by omega, by omega⟩

theorem bad_noAC {X n : ℕ} (h : Bad X) (hn : Central X n) :
    ¬ ((X-n).Prime ∧ (X+2-n).Prime) :=
  fun hp => h.2 n hn (Or.inr (Or.inr hp))

theorem bad_noAB {X n : ℕ} (h : Bad X) (hn : Central X n) :
    ¬ (n.Prime ∧ (X-n).Prime) :=
  fun hp => h.2 n hn (Or.inl hp)

theorem bad_noBC {X n : ℕ} (h : Bad X) (hn : Central X n) :
    ¬ (n.Prime ∧ (X+2-n).Prime) :=
  fun hp => h.2 n hn (Or.inr (Or.inl hp))

theorem disjunction_of_eventually_not_bad (h : ∀ᶠ X : ℕ in atTop, ¬ Bad X) :
    GapTwo ∨ AdjacentGoldbach := by
  classical
  by_cases hg : GapTwo
  · exact .inl hg
  right
  unfold GapTwo at hg
  push_neg at hg
  obtain ⟨P,hP⟩ := hg
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  refine ⟨max M (3*P), ?_⟩
  intro X hX hd
  by_contra hn
  apply hM X (by omega)
  refine ⟨hd, ?_⟩
  intro n hc hp
  unfold Central at hc
  rcases hp with hp | hp | hp
  · exact hn (.inl ⟨n,X-n,hp.1,hp.2,by omega⟩)
  · exact hn (.inr ⟨n,X+2-n,hp.1,hp.2,by omega⟩)
  · apply hP (X-n) (by omega) hp.1
    rw [show X-n+2=X+2-n by omega]
    exact hp.2

theorem disjunction_of_no_bad_sequence
    (h : ∀ S : ℕ → ℕ, Tendsto S atTop atTop → (∀ i, Bad (S i)) → False) :
    GapTwo ∨ AdjacentGoldbach := by
  classical
  apply disjunction_of_eventually_not_bad
  by_contra hno
  have hx : ∀ M : ℕ, ∃ X : ℕ, M ≤ X ∧ Bad X := by
    intro M
    by_contra! hM
    exact hno (eventually_atTop.mpr ⟨M,hM⟩)
  choose S hS hB using hx
  exact h S (tendsto_atTop_mono hS tendsto_id) hB

#print axioms admissible
#print axioms disjunction_of_no_bad_sequence
end EHReflect
