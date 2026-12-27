import EHReflect.FractionCompare

/-! The averaged quadratic form is continuous under uniform approximation on the actual segment. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {s M ε x y : ℝ} {p g : ℝ → ℝ}

theorem kerBound (hs : 0 < s) (hx : x ∈ Icc 0 s) (hp : Continuous p) (hM : 0 ≤ M)
    (hb : ∀ t ∈ Icc 0 s, p t ≤ M) : kernel p x (s-x) ≤ M := by
  rw [kernel,add_sub_cancel,div_le_iff₀ hs]
  apply joint_le (intPair hp _ _)
  intro r _ t _
  have hh := mixRange hx.1 (sub_nonneg.mpr hx.2) r t
  rw [add_sub_cancel] at hh
  rw [integrand,mul_comm]
  exact mul_le_mul (hb _ hh.1) hh.2.2 hh.2.1 hM

theorem Close.point (h : Close s M ε p g) (hs : 0 < s)
    (hp : Continuous p) (hg : Continuous g) (hx : x ∈ Icc 0 s) :
    p x*kernel p x (s-x) ≤ g x*kernel g x (s-x) + loss M ε := by
  let F := fun u => p x*p u+(-g x)*g u
  have hc : Continuous F := (continuous_const.mul hp).add (continuous_const.mul hg)
  have ha : ∀ t ∈ Icc 0 s, F t ≤ loss M ε := by
    intro t ht
    rw [show F t=p x*p t-g x*g t by unfold F;ring]
    exact (le_abs_self _).trans (product_error h.cap h.eps (h.diff x hx) (h.diff t ht)
      (h.size x hx) (h.size t ht))
  have hu := kerBound hs hx hc (lossNN h.cap h.eps) ha
  unfold F at hu
  rw [kernel_add (continuous_const.mul hp) (continuous_const.mul hg),kernel_mul,kernel_mul] at hu
  linarith only [hu]

theorem Close.stable (h : Close s M ε p g) (hs : 0 < s) (hu : s ≤ 1)
    (hp : Continuous p) (hg : Continuous g) :
    form s p p ≤ form s g g + loss M ε := by
  have hi := (hg.mul (along hg s)).intervalIntegrable (μ:=volume) 0 s
  have hi' : IntervalIntegrable (fun _ => loss M ε) volume 0 s :=
    continuous_const.intervalIntegrable _ _
  have he := intervalIntegral.integral_mono_on hs.le
    ((hp.mul (along hp s)).intervalIntegrable (μ:=volume) 0 s) (hi.add hi')
    (fun _ hx => h.point hs hp hg hx)
  rw [intervalIntegral.integral_add hi hi',intervalIntegral.integral_const,
    sub_zero,smul_eq_mul] at he
  exact he.trans (add_le_add le_rfl (mul_le_of_le_one_left (lossNN h.cap h.eps) hu))

#print axioms kerBound
#print axioms Close.point
#print axioms Close.stable
end EHReflect.Fractional
