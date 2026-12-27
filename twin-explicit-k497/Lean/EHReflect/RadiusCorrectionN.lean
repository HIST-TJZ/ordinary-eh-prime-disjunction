import EHReflect.RadiusParamMiss
import EHReflect.RadiusFiveCorrection

/-! A variable number of Bernstein correction passes. All price exponents
are actual products of the derivative-specific residual constants. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Filter Set MeasureTheory

def restN (d : ℕ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,f => f
  | k+1,f => restN d k (miss d f)

def correctionPrice (n : ℕ) : ℕ → ℝ
  | 0 => 1
  | k+1 => ((n:ℝ)+2*k+1)^2*correctionPrice n k

theorem coeffs_evalN (d k : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    f x-curve d (coeffs d k f) x = restN d k f x := by
  induction k generalizing f with
  | zero => simp [coeffs,restN,curve_const]
  | succ k ih =>
    rw [coeffs,curve_add,restN,← ih (miss d f)]
    unfold miss smooth
    ring

theorem restN_jet {d k n : ℕ} {B : ℝ} {f : ℝ → ℝ} (hd : 0<d)
    (hN : n+2*k ≤ d+2) (hf : Jet (Icc 0 1) (n+2*k) B f) :
    Jet (Icc 0 1) n (correctionPrice n k * B / (d:ℝ)^k) (restN d k f) := by
  induction k generalizing f B with
  | zero => simpa [restN,correctionPrice] using hf
  | succ k ih =>
    have hf' : Jet (Icc 0 1) (n+2*k+2) B f := by
      rw [show n+2*(k+1)=n+2*k+2 by omega] at hf
      exact hf
    have ha := miss_jet_param hd (by omega : n+2*k≤d) hf'
    have hb := ih (by omega) ha
    rw [restN]
    refine hb.mono (subset_refl _) (le_of_eq ?_)
    rw [correctionPrice,pow_succ]
    push_cast
    field_simp
    ring

def remN (d k : ℕ) (f : ℝ → ℝ) (x : ℝ) := restN d k f x * Real.smoothTransition (2-x)
def mainN (d k : ℕ) (f : ℝ → ℝ) (x : ℝ) := f x-remN d k f x

theorem mainN_eq (d k : ℕ) (f : ℝ → ℝ) :
    EqOn (mainN d k f) (curve d (coeffs d k f)) (Icc (0:ℝ) 1) := by
  intro x hx
  rw [mainN,remN,Real.smoothTransition.one_of_one_le (by linarith only [hx.2] : 1 ≤ 2-x),
    mul_one,← coeffs_evalN,sub_sub_cancel]

theorem remN_jet {d k : ℕ} {f : ℝ → ℝ} {B ε : ℝ} (hd : 0<d) (hN : 1+2*k≤d+2)
    (hf : Jet (Icc 0 1) (1+2*k) B f)
    (hb : 4*(correctionPrice 1 k*B/(d:ℝ)^k) ≤ ε) : Jet (Icc 0 1) 1 ε (remN d k f) := by
  have hg : Jet (Icc 0 1) 1 2 (fun x => Real.smoothTransition (2-x)) := by
    have ha := (Leibniz.precise 1 (by decide)).affine_global (le_refl 1)
      (by norm_num : |(-1:ℝ)| ≤ 1) 2 (Icc 0 1)
    simpa only [Leibniz.quotCap,one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using ha
  exact (((restN_jet hd hN hf).mul hg).mono (subset_refl _)
    ((show productPrice 1 (correctionPrice 1 k*B/(d:ℝ)^k) 2 = 4*(correctionPrice 1 k*B/(d:ℝ)^k) by
      rw [productPrice];ring).le.trans hb))

theorem remN_profile {d k : ℕ} {f : ℝ → ℝ} (h : Continuous (remN d k f)) : ProfileTest (remN d k f) := by
  obtain ⟨C,hC⟩ := Four.continuous_bound_right (b:=2) h (by
    intro x hx;rw [remN,Real.smoothTransition.zero_of_nonpos (by linarith : 2-x ≤ 0),mul_zero])
  exact ⟨h.measurable,C,(abs_nonneg _).trans (hC _ le_rfl),hC⟩

theorem remN_reference {d k : ℕ} {f : ℝ → ℝ} {ε u : ℝ}
    (h : Jet (Icc 0 1) 1 ε (remN d k f)) (hu : 0<u) (n : ℕ) :
    (∑ i ∈ range n, natInt i u 1 (rankSq (remN d k f))) ≤ ε^2 := by
  have hc := h.next.2.cont
  refine (refSq_bound hu zero_lt_one le_rfl (remN_profile h.cont) h.next.1 hc n).trans ?_
  unfold energy
  refine (intervalIntegral.integral_mono_on (g:=fun _ => ε^2) zero_le_one
    ((hc.pow 2).intervalIntegrable 0 1) (intervalIntegral.intervalIntegrable_const _) ?_).trans
      (by simp)
  intro x hx
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h.next.2.bound x hx) 2

#print axioms coeffs_evalN
#print axioms restN_jet
#print axioms remN_jet
#print axioms remN_reference
end EHReflect.Grid
