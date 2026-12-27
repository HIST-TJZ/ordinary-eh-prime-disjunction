import EHReflect.RadiusParamMiss
import EHReflect.RadiusTwoScaleTile

noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Filter Set MeasureTheory

def defect5 (d : ℕ) (f : ℝ → ℝ) := miss d (defect4 d f)
def rem5 (d : ℕ) (f : ℝ → ℝ) (x : ℝ) := defect5 d f x * Real.smoothTransition (2-x)
def main5 (d : ℕ) (f : ℝ → ℝ) (x : ℝ) := f x-rem5 d f x

theorem coeffs_eval5 (d : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    f x-curve d (coeffs d 5 f) x = defect5 d f x := by
  simp only [coeffs,curve_add,curve_const,defect5,defect4,miss,smooth]
  ring

theorem main5_eq (d : ℕ) (f : ℝ → ℝ) :
    EqOn (main5 d f) (curve d (coeffs d 5 f)) (Icc (0:ℝ) 1) := by
  intro x hx
  rw [main5,rem5,Real.smoothTransition.one_of_one_le (by linarith only [hx.2] : 1 ≤ 2-x),
    mul_one,← coeffs_eval5,sub_sub_cancel]

theorem defect5_jet {d : ℕ} {f : ℝ → ℝ} {B : ℝ} (hd : 10≤d) (hf : Jet (Icc 0 1) 11 B f) :
    Jet (Icc 0 1) 1 (14745600*B/(d:ℝ)^5) (defect5 d f) := by
  have hp : 0<d := by omega
  have h₁ := miss_jet_param hp (by omega : 9≤d) hf
  have h₂ := miss_jet_param hp (by omega : 7≤d) h₁
  have h₃ := miss_jet_param hp (by omega : 5≤d) h₂
  have h₄ := miss_jet_param hp (by omega : 3≤d) h₃
  have h₅ := miss_jet_param hp (by omega : 1≤d) h₄
  refine h₅.mono (subset_refl _) (le_of_eq ?_)
  push_cast
  field_simp
  ring

theorem rem5_jet {d : ℕ} {f : ℝ → ℝ} {B ε : ℝ} (hd : 10≤d) (hf : Jet (Icc 0 1) 11 B f)
    (hb : 4*(14745600*B/(d:ℝ)^5) ≤ ε) : Jet (Icc 0 1) 1 ε (rem5 d f) := by
  have hg : Jet (Icc 0 1) 1 2 (fun x => Real.smoothTransition (2-x)) := by
    have ha := (Leibniz.precise 1 (by decide)).affine_global (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) 2 (Icc 0 1)
    simpa only [Leibniz.quotCap,one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using ha
  exact (((defect5_jet hd hf).mul hg).mono (subset_refl _)
    ((show productPrice 1 (14745600*B/(d:ℝ)^5) 2 = 4*(14745600*B/(d:ℝ)^5) by
      rw [productPrice];ring).le.trans hb))

theorem rem5_profile {d : ℕ} {f : ℝ → ℝ} (h : Continuous (rem5 d f)) : ProfileTest (rem5 d f) := by
  obtain ⟨C,hC⟩ := Four.continuous_bound_right (b:=2) h (by
    intro x hx;rw [rem5,Real.smoothTransition.zero_of_nonpos (by linarith : 2-x ≤ 0),mul_zero])
  exact ⟨h.measurable,C,(abs_nonneg _).trans (hC _ le_rfl),hC⟩

theorem rem5_reference {d : ℕ} {f : ℝ → ℝ} {ε u : ℝ}
    (h : Jet (Icc 0 1) 1 ε (rem5 d f)) (hu : 0<u) (n : ℕ) :
    (∑ i ∈ range n, natInt i u 1 (rankSq (rem5 d f))) ≤ ε^2 := by
  have hc := h.next.2.cont
  refine (refSq_bound hu zero_lt_one le_rfl (rem5_profile h.cont) h.next.1 hc n).trans ?_
  unfold energy
  refine (intervalIntegral.integral_mono_on (g:=fun _ => ε^2) zero_le_one
    ((hc.pow 2).intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const _) ?_).trans
      (by simp)
  intro x hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.next.2.bound x hx) 2

#print axioms defect5_jet
#print axioms rem5_jet
#print axioms rem5_reference
end EHReflect.Grid
