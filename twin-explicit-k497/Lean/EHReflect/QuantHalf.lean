import EHReflect.QuantBands

/-! Finite-precision version of the successive half-profile argument. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Filter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a c : Ω → Parts} {P M H : ℝ}

def GainCost (M : ℝ) :=
  0 ≤ M ∧ ∀ x, |gain x| ≤ M ∧ |deriv gain x| ≤ M ∧ |deriv (deriv gain) x| ≤ M

def charge (P M H : ℝ) (n : ℕ) :=
  price P M H*((1-rho)⁻¹*(1-rho)⁻¹)*rho^n*(1-rho)⁻¹

theorem charge_limit (P M H : ℝ) :
    Tendsto (charge P M H) atTop (nhds 0) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one rho_pos.le rho_lt
  simpa [charge] using
    ((ht.const_mul (price P M H*((1-rho)⁻¹*(1-rho)⁻¹))).mul_const ((1-rho)⁻¹))

theorem charge_bound (hm : GainCost M) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    (hod : ∀ᵐ w ∂μ, (a w).sum = 1 ∧ Odd (a w).length)
    {Y : Parts → ℝ} (hy : FourthTest Y H)
    (hi : ∀ n, Integrable (fun w => Q (approximant n) (a w) * Y (c w)) μ) (i : ℕ) :
    |(∫ w, Q (approximant i) (a w) * Y (c w) ∂μ) -
      ∫ w, single (a w) * Y (c w) ∂μ| ≤ charge P M H i := by
  refine tail_integral rho_pos.le rho_lt hi
    (priced_projection (M := M) (fun n => ⟨_, step_center hm.1 hm.2 n⟩)
      hP ha hc h₁ h₂ hy hi) ?_ i
  filter_upwards [hod] with w hw
  filter_upwards [Q_eventually approximant approximant_limit (a w)] with n hn
  rw [hn, Q_half_rankOne hw.1 hw.2, single]

theorem charge_pair (hm : GainCost M) (hP : 0 ≤ P)
    (ha : Measurable a) (hc : Measurable c) (h₁ : Projection μ a c P) (h₂ : Projection μ c a P)
    (hod : ∀ᵐ w ∂μ, (a w).sum = 1 ∧ Odd (a w).length ∧ (c w).sum = 1 ∧ Odd (c w).length)
    (hn : ∀ᵐ w ∂μ, ¬ ((a w).length = 1 ∧ (c w).length = 1))
    (i j : ℕ) (hy : FourthTest (Q (approximant j)) H)
    (hi : ∀ n, Integrable (fun w => Q (approximant n) (a w) * Q (approximant j) (c w)) μ)
    (hj : ∀ n, Integrable (fun w => Q (approximant n) (c w) * single (a w)) μ) :
    |∫ w, Q (approximant i) (a w) * Q (approximant j) (c w) ∂μ| ≤
       charge P M H i + charge P M 1 j := by
  have hA := charge_bound hm hP ha hc h₁ h₂ (hod.mono fun _ h => ⟨h.1,h.2.1⟩) hy hi i
  have hB := charge_bound hm hP hc ha h₂ h₁ (hod.mono fun _ h => h.2.2) single_fourth hj j
  have hz : (∫ w, single (c w) * single (a w) ∂μ) = 0 := by
    rw [← integral_zero Ω ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [hn] with w hw
    by_cases he : (a w).length = 1
    · have hne : (c w).length ≠ 1 := fun hh => hw ⟨he,hh⟩
      simp [single,rankOne,hne]
    · simp [single,rankOne,he]
  rw [hz,sub_zero] at hB
  simp_rw [mul_comm (Q (approximant j) _) (single _)] at hB
  have he (x y : ℝ) : |x| ≤ |x-y| + |y| := by
    simpa only [sub_zero] using abs_sub_le x y 0
  exact le_trans (he _ _) (add_le_add hA hB)

#print axioms charge_pair
end EHReflect.Four
