import EHReflect.GridSeries

/-! The error is cut off outside the tested interval. The continued profile is bounded on the half-line and has an explicit derivative energy. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Filter Set MeasureTheory

def rem (d : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  defect4 d f x * Real.smoothTransition (2-x)

def main (d : ℕ) (f : ℝ → ℝ) (x : ℝ) := f x - rem d f x

theorem main_eq (d : ℕ) (f : ℝ → ℝ) :
    EqOn (main d f) (curve d (coeffs d 4 f)) (Icc (0:ℝ) 1) := by
  intro x hx
  rw [main,rem,Real.smoothTransition.one_of_one_le (by linarith only [hx.2] : 1 ≤ 2-x),
    mul_one,← coeffs_eval,sub_sub_cancel]

variable {d : ℕ} {f : ℝ → ℝ} {B ε : ℝ}

theorem rem_jet (hd : 8 ≤ d) (hf : Jet (Icc 0 1) 9 B f)
    (hb : 4*((128/(d:ℝ))^4*B) ≤ ε) :
    Jet (Icc 0 1) 1 ε (rem d f) := by
  have hg : Jet (Icc 0 1) 1 2 (fun x => Real.smoothTransition (2-x)) := by
    have ha := (Leibniz.precise 1 (by decide)).affine_global (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) 2 (Icc 0 1)
    simpa only [Leibniz.quotCap,one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using ha
  exact ((high_jet hd hf).mul hg).mono (subset_refl _)
    ((show productPrice 1 ((128/(d:ℝ))^4*B) 2 = 4*((128/(d:ℝ))^4*B) by
      rw [productPrice];ring).le.trans hb)

theorem rem_profile (h : Continuous (rem d f)) : ProfileTest (rem d f) := by
  obtain ⟨C,hC⟩ := Four.continuous_bound_right (b:=2) h (by
    intro x hx
    rw [rem,Real.smoothTransition.zero_of_nonpos (by linarith : 2-x ≤ 0),mul_zero])
  exact ⟨h.measurable,C,(abs_nonneg _).trans (hC _ le_rfl),hC⟩

theorem rem_reference (h : Jet (Icc 0 1) 1 ε (rem d f)) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    (∑ i ∈ range n, natInt i u 1 (rankSq (rem d f))) ≤ ε^2 := by
  have hc := h.next.2.cont
  refine (refSq_bound hu zero_lt_one le_rfl (rem_profile h.cont) h.next.1 hc n).trans ?_
  unfold energy
  refine (intervalIntegral.integral_mono_on (g:=fun _ => ε^2) zero_le_one
    ((hc.pow 2).intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const _) ?_).trans
      (by simp)
  intro x hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.next.2.bound x hx) 2

#print axioms main_eq
#print axioms rem_jet
#print axioms rem_profile
#print axioms rem_reference
end EHReflect.Grid
