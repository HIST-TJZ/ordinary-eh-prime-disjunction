import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import EHReflect.SpeedConclusion

/-! Differentiating finite divisor differences and averaging over every row-dependent displacement. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {β : Type*} {f g : ℝ → ℝ} {e t : ℝ}

theorem derivative (h : ∀ x, HasDerivAt f (g x) x) (l : Parts) (t : ℝ) :
    HasDerivAt (diff l f) (diff l g t) t := by
  induction l generalizing t with
  | nil => exact h t
  | cons x l ih => exact (ih t).sub ((ih (t+x)).comp_add_const t x)

theorem move (he : 0 < e) (ht : |t| ≤ e) (h : ∀ x, HasDerivAt f (g x) x)
    (hc : Continuous g) (l : Parts) :
    |diff l f t - Q f l| ≤ ∫ z in (-e)..e, |diff l g z| := by
  have hv : Continuous (diff l g) := diff_cont (l:=fun _ : ℝ => l) continuous_const hc continuous_id
  have h' (a b : ℝ) (h₀ : -e ≤ a) (h₁ : a ≤ b) (h₂ : b ≤ e) :
      |diff l f b - diff l f a| ≤ ∫ z in (-e)..e, |diff l g z| := by
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => derivative h l x) (hv.intervalIntegrable a b)]
    exact (intervalIntegral.abs_integral_le_integral_abs h₁).trans
      (intervalIntegral.integral_mono_interval h₀ h₁ h₂
        (Eventually.of_forall fun _ => abs_nonneg _) (hv.abs.intervalIntegrable _ _))
  rcases le_total 0 t with h₀|h₀
  · exact h' 0 t (by linarith) h₀ (abs_le.mp ht).2
  rw [abs_sub_comm]
  exact h' t 0 (abs_le.mp ht).1 h₀ he.le

theorem interleave (R : Row β Pair) (E : ℝ → Pair → ℝ)
    (hc : ∀ w, Continuous (fun z => E z w)) {C : ℝ} (he : 0 < e)
    (hh : ∀ z ∈ Icc (-e) e, R.eval (E z) ≤ C) :
    R.eval (fun w => ∫ z in (-e)..e, E z w) ≤ 2*e*C := by
  let G := fun b z => R.w b * E z (R.point b)
  have hg (b : β) : Continuous (G b) := continuous_const.mul (hc _)
  have hp : Continuous (fun z => R.eval (E z)) := continuous_finset_sum _ (fun b _ => hg b)
  have hu := intervalIntegral.integral_mono_on (μ:=volume) (by linarith : -e ≤ e)
    (hp.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _) hh
  rw [intervalIntegral.integral_const,smul_eq_mul,show e- -e = 2*e by ring] at hu
  refine le_trans (le_of_eq ?_) hu
  change _ = ∫ z in (-e)..e, ∑ b ∈ R.tab, G b z
  rw [intervalIntegral.integral_finset_sum (fun b _ => (hg b).intervalIntegrable _ _)]
  exact sum_congr rfl fun b _ => (intervalIntegral.integral_const_mul _ _).symm

#print axioms derivative
#print axioms move
#print axioms interleave

end EHReflect.Resolution.Mirror
