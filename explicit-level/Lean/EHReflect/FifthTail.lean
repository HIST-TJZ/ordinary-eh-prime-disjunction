import EHReflect.FifthSum

/-! Pass to the half-profile limit, with a convergent error starting at any fixed scale. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Parts} {P M D : ℝ}

theorem rate : rho^4 < 1 := pow_lt_one₀ rho_pos.le rho_lt (by decide)

def due (D : ℝ) (n : ℕ) := D*(1-rho)⁻¹*(rho^4)^n*(1-rho^4)⁻¹

theorem paid (hc : Cost P M D) (hm : GainCost M) (hP : 0 ≤ P)
    (hu : Measurable u) (hv : Measurable v) (h : Projection μ u v P)
    (hs : ∀ᵐ w ∂μ, (v w).sum = 1)
    (hod : ∀ᵐ w ∂μ, (u w).sum = 1 ∧ Odd (u w).length)
    (hi : ∀ n, Integrable (fun w => Q (approximant n) (u w) * Four.single (v w)) μ) (i : ℕ) :
    |(∫ w, Q (approximant i) (u w) * Four.single (v w) ∂μ) -
      ∫ w, Four.single (u w) * Four.single (v w) ∂μ| ≤ due D i := by
  refine tail_integral (pow_nonneg rho_pos.le 4) rate hi ?_ ?_ i
  · intro n
    have hstep := step_center hm.1 hm.2 n
    have eq (w : Ω) : Q (approximant (n+1)) (u w)*Four.single (v w) -
        Q (approximant n) (u w)*Four.single (v w)
        = Q (fun t => approximant (n+1) t - approximant n t) (u w)*Four.single (v w) := by
      simp only [Q,diff_sub,sub_mul]
    simp_rw [eq]
    apply bands hc hP hu hv h hs hstep
    simp_rw [← eq]
    exact (hi (n+1)).sub (hi n)
  · filter_upwards [hod] with w hw
    filter_upwards [Q_eventually approximant approximant_limit (u w)] with n hn
    simp only [hn, Q_half_rankOne hw.1 hw.2, Four.single]

#print axioms paid

end EHReflect.Resolution.Fifth
