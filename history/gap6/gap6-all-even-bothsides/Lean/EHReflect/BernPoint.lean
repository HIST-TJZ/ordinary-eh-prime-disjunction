import EHReflect.SplitBase
import Mathlib.Analysis.SpecialFunctions.Bernstein

/-! Bernstein approximation for bounded monotone weights, including jumps. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

structure Rise (w : ℝ → ℝ) : Prop where
  mono : Monotone w
  nn : ∀ x, 0 ≤ w x
  le : ∀ x, w x ≤ 1

theorem Rise.meas {w : ℝ → ℝ} (h : Rise w) : Measurable w := h.mono.measurable

theorem Rise.abs {w : ℝ → ℝ} (h : Rise w) (x : ℝ) : |w x| ≤ 1 := by
  rw [abs_of_nonneg (h.nn x)]
  exact h.le x

theorem Rise.local_bound {w : ℝ → ℝ} (h : Rise w) {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    |w x - w y| ≤ w (x+a)-w (x-a) + (1/a^2)*(x-y)^2 := by
  rcases le_or_gt |x-y| a with hm|hm
  · obtain ⟨hl,hu⟩ := abs_le.mp hm
    have h₀ := h.mono (show x-a ≤ y by linarith)
    have h₁ := h.mono (show y ≤ x+a by linarith)
    have h₂ := h.mono (show x-a ≤ x by linarith)
    have h₃ := h.mono (show x ≤ x+a by linarith)
    have h₄ : 0 ≤ 1/a^2*(x-y)^2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  · have h₀ : |w x - w y| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [h.nn x,h.le x,h.nn y,h.le y]
    have h₁ := h.mono (show x-a ≤ x+a by linarith)
    have h₂ : 1 ≤ 1/a^2*(x-y)^2 := by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),one_mul]
      exact sq_le_sq.mpr ((abs_of_pos ha).trans_le hm.le)
    linarith

def bernAtom (n k : ℕ) (x : ℝ) :=
  (n.choose k : ℝ) * x^k * (1-x)^(n-k)

def bernTest (n : ℕ) (w : ℝ → ℝ) (x : ℝ) :=
  ∑ k : Fin (n+1), w (bernstein.z k) * bernAtom n k x

theorem bernAtom_cont (n k : ℕ) : Continuous (bernAtom n k) := by unfold bernAtom; fun_prop

theorem bernTest_cont (n : ℕ) (w : ℝ → ℝ) : Continuous (bernTest n w) :=
  continuous_finset_sum _ fun k _ => continuous_const.mul (bernAtom_cont n k)

theorem bern_point {w : ℝ → ℝ} (h : Rise w) {a : ℝ} {n : ℕ} (ha : 0 < a) (hn : 0 < (n:ℝ))
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |w x - bernTest n w x| ≤ w (x+a)-w (x-a) + 1/a^2 * (1/n) := by
  have hm : (∑ k : Fin (n+1), bernAtom n k x) = 1 := by
    simpa only [bernAtom,bernstein_apply] using bernstein.probability n ⟨x,hx⟩
  have hv : (∑ k : Fin (n+1), (x - (bernstein.z k : ℝ))^2 * bernAtom n k x) =
      x*(1-x)/n := by
    simpa only [bernAtom,bernstein_apply] using bernstein.variance hn ⟨x,hx⟩
  have h₁ : w x - bernTest n w x =
      ∑ k : Fin (n+1), (w x-w (bernstein.z k))*bernAtom n k x := by
    simp only [sub_mul,sum_sub_distrib,← mul_sum,hm,bernTest,mul_one]
  rw [h₁]
  apply (abs_sum_le_sum_abs _ _).trans
  have h₂ : ∀ k : Fin (n+1), 0 ≤ bernAtom n k x := by
    intro k
    simpa only [bernAtom,bernstein_apply] using
      (bernstein_nonneg (n:=n) (ν:=k) (x:=⟨x,hx⟩))
  have h₃ := sum_le_sum (s:= (univ : Finset (Fin (n+1)))) (fun k _ =>
    mul_le_mul_of_nonneg_right (h.local_bound ha x (bernstein.z k)) (h₂ k))
  simp only [abs_mul,abs_of_nonneg (h₂ _)]
  apply h₃.trans
  simp only [add_mul,sum_add_distrib,mul_assoc,← mul_sum,hv,hm,mul_one]
  apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (x-1/2)]) hn.le) (by positivity)

#print axioms bern_point
end EHReflect
