import EHReflect.SmoothBump

/-! Quantitative control of the tail of a convergent sequence of
integrals, in a form adapted to the two successive half profiles. -/
noncomputable section
namespace EHReflect.Four
open Filter MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem tail_integral {f : ℕ → Ω → ℝ} {g : Ω → ℝ} {r C : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) (hi : ∀ k, Integrable (f k) μ)
    (hinc : ∀ k : ℕ, (∫ w, ‖f (k+1) w - f k w‖ ∂μ) ≤ C*r^k)
    (hl : ∀ᵐ w ∂μ, ∀ᶠ k in atTop, f k w = g w) (n : ℕ) :
    |(∫ w, f n w ∂μ) - ∫ w, g w ∂μ| ≤ (C*r^n)*(1-r)⁻¹ := by
  let F : ℕ → Ω → ℝ := fun j => f (n+j)
  let a : ℕ → ℝ := fun j => ∫ w, increments F j w ∂μ
  have hi' : ∀ j, Integrable (increments F j) μ := by
    rintro (_|j)
    · exact hi n
    · exact (hi _).sub (hi _)
  have hb : ∀ j, (∫ w, ‖increments F (j+1) w‖ ∂μ) ≤ C*r^n*r^j := by
    intro j
    rw [mul_assoc,← pow_add]
    exact hinc (n+j)
  have hs := (summable_geometric_of_lt_one hr hr').mul_left (C*r^n)
  have ht : Summable fun j => ∫ w, ‖increments F j w‖ ∂μ := by
    rw [← summable_nat_add_iff 1]
    exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hb hs
  have ha : Summable a :=
    Summable.of_norm_bounded _ ht (fun j => norm_integral_le_integral_norm _)
  have he : (∑' j, a j) = ∫ w, g w ∂μ := by
    refine (integral_tsum_of_summable_integral_norm hi' ht).trans ?_
    apply integral_congr_ae
    have hx : Tendsto (fun j : ℕ => n+j) atTop atTop :=
      tendsto_atTop_mono (fun j => Nat.le_add_left j _) tendsto_id
    filter_upwards [hl] with w hw
    exact increments_tsum F w (g w) (hx.eventually hw)
  have hn : ∀ j, ‖a (j+1)‖ ≤ C*r^n*r^j :=
    fun j => (norm_integral_le_integral_norm (increments F (j+1))).trans (hb j)
  have hu : Summable fun j => ‖a (j+1)‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hs
  rw [← he,ha.tsum_eq_zero_add,show a 0 = ∫ w, f n w ∂μ by rfl,
    sub_add_cancel_left,abs_neg,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hu).trans ((hu.tsum_le_tsum hn hs).trans_eq ?_)
  rw [tsum_mul_left,tsum_geometric_of_lt_one hr hr']

theorem pair_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    (∑' p : ℕ × ℕ, r^p.1*r^p.2) = (1-r)⁻¹ * (1-r)⁻¹ := by
  rw [(geometric_pair hr hr').tsum_prod]
  simp only [tsum_mul_left,tsum_geometric_of_lt_one hr hr']
  rw [tsum_mul_right,tsum_geometric_of_lt_one hr hr']

#print axioms tail_integral
#print axioms pair_series
end EHReflect.Four
