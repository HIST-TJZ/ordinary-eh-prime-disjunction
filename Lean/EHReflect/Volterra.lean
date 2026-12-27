import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! A comparison estimate for an integral recurrence with arbitrarily many different states.
The state space requires neither a measure nor a topology. Exceptional children are allowed.
-/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set
open scoped Topology

def cap (a P Q : ℝ) : ℝ := P/a + 2*Q/√a

def barrier (a P Q s : ℝ) : ℝ :=
  cap a P Q - Q * s ^ (-(1/2 : ℝ))

theorem invsqrt_eq {s : ℝ} (hs : 0 ≤ s) :
    s ^ (-(1/2 : ℝ)) = (√s)⁻¹ := by
  rw [Real.rpow_neg hs, Real.sqrt_eq_rpow]

theorem self_times_invsqrt {s : ℝ} (hs : 0 < s) :
    s * s ^ (-(1/2 : ℝ)) = √s := by
  rw [invsqrt_eq hs.le, ← div_eq_mul_inv, div_eq_iff (Real.sqrt_pos.mpr hs).ne']
  exact (Real.mul_self_sqrt hs.le).symm

theorem barrier_bounds {s a P Q : ℝ} (ha : 0 < a) (hs : a ≤ s)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) :
    0 ≤ barrier a P Q s ∧ barrier a P Q s ≤ cap a P Q := by
  rw [barrier, invsqrt_eq (ha.le.trans hs), ← div_eq_mul_inv]
  have h0 : 0 < √a := Real.sqrt_pos.mpr ha
  have h₁ := div_le_div_of_nonneg_left hQ h0 (Real.sqrt_le_sqrt hs)
  constructor
  · unfold cap
    rw [mul_div_assoc]
    linarith [div_nonneg hP ha.le, div_nonneg hQ h0.le]
  · exact sub_le_self _ (by positivity)

theorem barrier_int (a P Q s : ℝ) :
    IntervalIntegrable (barrier a P Q) volume a s :=
  (intervalIntegral.intervalIntegrable_const _).sub
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1:ℝ) < -(1/2 : ℝ))).const_mul Q)

theorem barrier_integral {s a : ℝ} (ha : 0 < a) (hs : 0 < s) (P Q : ℝ) :
    P + Q*√s + (∫ t in a..s, barrier a P Q t) = s * barrier a P Q s := by
  have hi := intervalIntegral.intervalIntegrable_rpow'
    (by norm_num : (-1:ℝ) < -(1/2 : ℝ)) (a := a) (b := s)
  unfold barrier
  rw [intervalIntegral.integral_sub (intervalIntegral.intervalIntegrable_const _) (hi.const_mul Q),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1:ℝ) < -(1/2 : ℝ))),
    show -(1/2:ℝ)+1 = 1/2 by norm_num, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h₁ : a * cap a P Q = P + 2*Q*√a := by
    unfold cap
    rw [mul_add, mul_div_cancel₀ _ ha.ne', div_eq_mul_inv]
    rw [show a * (2*Q*(√a)⁻¹) = 2*Q*(a * (√a)⁻¹) by ring,
      ← invsqrt_eq ha.le, self_times_invsqrt ha]
  have h₂ := self_times_invsqrt hs
  linarith only [h₁, congrArg (fun x => Q*x) h₂]

theorem integral_comparison_ae {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (h : ∀ᵐ t ∂volume.restrict (Ioc a b), f t ≤ g t) :
    (∫ t in a..b, f t) ≤ ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.integral_mono_ae hf.1 hg.1 h

/-- A general recurrence on a tree of states with a real residual size.
The error is paid only above a positive truncation radius a. -/
theorem tree_comparison {ι : Type*} (valid : ι → Prop) (s F : ι → ℝ) (next : ι → ℝ → ι)
    {a P Q M : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hM : 0 ≤ M)
    (hsize : ∀ i, valid i → a ≤ s i)
    (hstart : ∀ i, valid i → F i ≤ M * s i)
    (hchild : ∀ i, valid i → ∀ᵐ t ∂volume.restrict (Ioc a (s i)),
      valid (next i t) ∧ s (next i t) = t)
    (hi : ∀ i, valid i → IntervalIntegrable (fun t => F (next i t)) volume a (s i))
    (hrec : ∀ i, valid i → s i * F i ≤ P + Q*√(s i) +
      ∫ t in a..s i, F (next i t)) :
    ∀ i, valid i → F i ≤ barrier a P Q (s i) := by
  have hiter : ∀ n : ℕ, ∀ i, valid i →
      F i ≤ barrier a P Q (s i) + (M * (1/2:ℝ)^n) * s i := by
    intro n
    induction n with
    | zero =>
      intro i hv
      rw [pow_zero, mul_one]
      exact (hstart i hv).trans (le_add_of_nonneg_left
        (barrier_bounds ha (hsize i hv) hP hQ).1)
    | succ n ih =>
      intro i hv
      have hsi := hsize i hv
      have hp := ha.trans_le hsi
      let c := M * (1/2:ℝ)^n
      have hc : 0 ≤ c := by unfold c; positivity
      have hb := barrier_int a P Q (s i)
      have hl : IntervalIntegrable (fun t => c*t) volume a (s i) :=
        intervalIntegral.intervalIntegrable_id.const_mul c
      have hineq := integral_comparison_ae hsi (hi i hv) (hb.add hl) (by
        filter_upwards [hchild i hv] with t ht
        simpa only [ht.2] using ih (next i t) ht.1)
      rw [intervalIntegral.integral_add hb hl, intervalIntegral.integral_const_mul, integral_id]
        at hineq
      have he := barrier_integral ha hp P Q
      apply le_of_mul_le_mul_left _ hp
      rw [pow_succ, ← mul_assoc M]
      change s i * F i ≤ s i * (barrier a P Q (s i) + c * (1/2) * s i)
      linarith only [hrec i hv, hineq, he, mul_nonneg hc (sq_nonneg a)]
  intro i hv
  have tend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)
  have ht : Tendsto (fun n : ℕ => barrier a P Q (s i) + M*(1/2 : ℝ)^n*s i) atTop
      (𝓝 (barrier a P Q (s i))) := by
    simpa using (((tend.const_mul M).mul_const (s i)).const_add (barrier a P Q (s i)))
  exact ge_of_tendsto ht (Eventually.of_forall (fun n => hiter n i hv))

#print axioms barrier_integral
#print axioms tree_comparison
end EHReflect
