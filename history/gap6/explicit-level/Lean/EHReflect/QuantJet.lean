import EHReflect.SmoothBump
import Mathlib.Data.Complex.ExponentialBounds

/-! Derivative bounds on a specified set. Smoothness identities themselves
are global, so the same operations may be composed and differentiated. -/
noncomputable section
namespace EHReflect.Resolution
open Set

def Jet (S : Set ℝ) : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, B, F => 0 ≤ B ∧ (∀ x ∈ S, |F x| ≤ B) ∧ Continuous F
  | k+1, B, F => 0 ≤ B ∧ (∀ x ∈ S, |F x| ≤ B) ∧
      ∃ g, (∀ x, HasDerivAt F (g x) x) ∧ Jet S k B g

namespace Jet
variable {S T : Set ℝ} {n : ℕ} {B C : ℝ} {F G : ℝ → ℝ}

theorem nn (h : Jet S n B F) : 0 ≤ B := by cases n <;> exact h.1
theorem bound (h : Jet S n B F) : ∀ x ∈ S, |F x| ≤ B := by cases n <;> exact h.2.1
theorem next (h : Jet S (n+1) B F) :
    (∀ x, HasDerivAt F (deriv F x) x) ∧ Jet S n B (deriv F) := by
  obtain ⟨g,hg,hg'⟩ := h.2.2
  rw [show deriv F = g from funext fun x => (hg x).deriv]
  exact ⟨hg,hg'⟩

theorem cont (h : Jet S n B F) : Continuous F := by
  cases n with
  | zero => exact h.2.2
  | succ n => exact continuous_iff_continuousAt.mpr fun x => (h.next.1 x).continuousAt

theorem mono (h : Jet S n B F) (hS : T ⊆ S) (hB : B ≤ C) : Jet T n C F := by
  induction n generalizing F with
  | zero => exact ⟨h.nn.trans hB,fun x hx => (h.bound x (hS hx)).trans hB,h.cont⟩
  | succ n ih => exact ⟨h.nn.trans hB,fun x hx => (h.bound x (hS hx)).trans hB,
      _,h.next.1,ih h.next.2⟩

theorem lower (h : Jet S (n+1) B F) : Jet S n B F := by
  induction n generalizing F with
  | zero => exact ⟨h.nn,h.bound,h.cont⟩
  | succ n ih => exact ⟨h.nn,h.bound,_,h.next.1,ih h.next.2⟩

theorem univ (h : Jet Set.univ n B F) (S : Set ℝ) : Jet S n B F :=
  h.mono (subset_univ _) le_rfl

theorem smooth (h : Jet (Icc 0 1) n B F) (hz : ∀ x : ℝ, 1 < x → F x = 0) :
    SmoothCost n B F := by
  induction n generalizing F with
  | zero =>
    refine ⟨h.cont,fun x hx => ?_⟩
    rcases le_or_gt x 1 with hu|hu
    · exact h.bound x ⟨hx,hu⟩
    · rw [hz x hu,abs_zero]
      exact h.nn
  | succ n ih =>
    refine ⟨fun x hx => ?_,_,h.next.1,ih h.next.2 (Four.zero_deriv_tail hz)⟩
    rcases le_or_gt x 1 with hu|hu
    · exact h.bound x ⟨hx,hu⟩
    · rw [hz x hu,abs_zero]
      exact h.nn

theorem const (S : Set ℝ) (n : ℕ) {b : ℝ} (h : |b| ≤ B) :
    Jet S n B (fun _ => b) := by
  have hb := (abs_nonneg b).trans h
  induction n generalizing b with
  | zero => exact ⟨hb,fun _ _ => h,continuous_const⟩
  | succ n ih => exact ⟨hb,fun _ _ => h,fun _ => 0,fun x => hasDerivAt_const x b,
      ih (by simpa using hb)⟩

theorem affine {b c : ℝ} (S : Set ℝ) (n : ℕ) (hb : |b| ≤ B)
    (hu : ∀ x ∈ S, |b*x+c| ≤ B) : Jet S n B (fun x => b*x+c) := by
  have hp := (abs_nonneg b).trans hb
  cases n with
  | zero => exact ⟨hp,hu,by fun_prop⟩
  | succ n =>
    refine ⟨hp,hu,fun _ => b,?_,const S n hb⟩
    intro x
    simpa using (((hasDerivAt_id' x).const_mul b).add_const c)

theorem sub (h : Jet S n B F) (g : Jet S n C G) :
    Jet S n (B+C) (fun x => F x - G x) := by
  have hp := add_nonneg h.nn g.nn
  induction n generalizing F G with
  | zero => exact ⟨hp,fun x hx => (abs_sub _ _).trans (add_le_add (h.bound x hx) (g.bound x hx)),
      h.cont.sub g.cont⟩
  | succ n ih => exact ⟨hp,fun x hx => (abs_sub _ _).trans (add_le_add (h.bound x hx) (g.bound x hx)),
      fun x => deriv F x - deriv G x,fun x => (h.next.1 x).sub (g.next.1 x),ih h.next.2 g.next.2⟩

theorem add (h : Jet S n B F) (g : Jet S n C G) :
    Jet S n (B+C) (fun x => F x + G x) := by
  have hp := add_nonneg h.nn g.nn
  induction n generalizing F G with
  | zero => exact ⟨hp,fun x hx => (abs_add_le _ _).trans (add_le_add (h.bound x hx) (g.bound x hx)),
      h.cont.add g.cont⟩
  | succ n ih => exact ⟨hp,fun x hx => (abs_add_le _ _).trans (add_le_add (h.bound x hx) (g.bound x hx)),
      fun x => deriv F x + deriv G x,fun x => (h.next.1 x).add (g.next.1 x),ih h.next.2 g.next.2⟩

theorem scale (h : Jet S n B F) (a : ℝ) :
    Jet S n (B*|a|) (fun x => F x*a) := by
  have hp := mul_nonneg h.nn (abs_nonneg a)
  induction n generalizing F with
  | zero => exact ⟨hp,fun x hx => by rw [abs_mul]; gcongr; exact h.bound _ hx,
      h.cont.mul continuous_const⟩
  | succ n ih => exact ⟨hp,fun x hx => by rw [abs_mul]; gcongr; exact h.bound _ hx,
      fun x => deriv F x*a,fun x => (h.next.1 x).mul_const a,ih h.next.2⟩

#print axioms smooth
#print axioms affine
end Jet
end EHReflect.Resolution
