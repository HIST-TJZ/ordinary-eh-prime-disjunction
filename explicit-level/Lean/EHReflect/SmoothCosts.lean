import EHReflect.ProfileTest
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The control of a divided difference loses exactly one derivative. -/
noncomputable section
namespace EHReflect
open Set

def SmoothCost : ℕ → ℝ → (ℝ → ℝ) → Prop
  | 0, B, F => Continuous F ∧ ∀ x, 0 ≤ x → |F x| ≤ B
  | k+1, B, F => (∀ x, 0 ≤ x → |F x| ≤ B) ∧
      ∃ g, (∀ x, HasDerivAt F (g x) x) ∧ SmoothCost k B g

def quotientStep (F : ℝ → ℝ) (h x : ℝ) := stepDiff F h x / h

namespace SmoothCost
variable {B : ℝ} {k : ℕ} {F : ℝ → ℝ}

theorem bound (h : SmoothCost k B F) : ∀ x, 0 ≤ x → |F x| ≤ B := by
  cases k with
  | zero => exact h.2
  | succ k => exact h.1

theorem nn (h : SmoothCost k B F) : 0 ≤ B := (abs_nonneg _).trans (h.bound 0 le_rfl)

theorem cont (h : SmoothCost k B F) : Continuous F := by
  cases k with
  | zero => exact h.1
  | succ k =>
    obtain ⟨g,hg,_⟩ := h.2
    exact continuous_iff_continuousAt.mpr (fun x => (hg x).continuousAt)

theorem profile (h : SmoothCost k B F) : ProfileTest F := ⟨h.cont.measurable,B,h.nn,h.bound⟩

theorem quotient_bound (h : SmoothCost (k+1) B F) {t : ℝ} (ht : 0 < t)
    (x : ℝ) (hx : 0 ≤ x) : |quotientStep F t x| ≤ B := by
  obtain ⟨g,hd,hg⟩ := h.2
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope F g
    (show x < x+t by linarith) h.cont.continuousOn (fun z _ => hd z)
  have hb := hg.bound y (hx.trans hy.1.le)
  rw [he,add_sub_cancel_left,abs_div,abs_sub_comm] at hb
  rw [quotientStep,stepDiff,abs_div]
  exact hb

theorem quotient (h : SmoothCost (k+1) B F) {t : ℝ} (ht : 0 < t) :
    SmoothCost k B (quotientStep F t) := by
  induction k generalizing F with
  | zero =>
    exact ⟨(stepDiff_continuous h.cont t).div_const t,h.quotient_bound ht⟩
  | succ k ih =>
    obtain ⟨g,hd,hg⟩ := h.2
    exact ⟨h.quotient_bound ht,quotientStep g t,fun x => (stepDiff_deriv hd t x).div_const t,ih hg⟩

theorem mono {D : ℝ} (h : SmoothCost k B F) (hle : B ≤ D) : SmoothCost k D F := by
  induction k generalizing F with
  | zero => exact ⟨h.cont, fun x hx => (h.bound x hx).trans hle⟩
  | succ k ih =>
    obtain ⟨g,hd,hg⟩ := h.2
    exact ⟨fun x hx => (h.bound x hx).trans hle, g,hd,ih hg⟩

end SmoothCost

theorem Q_quotient (F : ℝ → ℝ) {x : ℝ} (hx : 0 < x) (l : Parts) :
    Q F (x::l) = x * Q (quotientStep F x) l := by
  have he : stepDiff F x = fun v => x * quotientStep F x v := by
    funext v
    unfold quotientStep
    field_simp
  rw [Q_step,he,Q,diff_mul]
  rfl

#print axioms SmoothCost.quotient
end EHReflect
