import EHReflect.PrimeAbel

/-! An arbitrarily small linear error with a uniform additive
constant. All arguments are ordinary prime counts. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology

theorem theta_linear (he : OrdinaryEH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, |theta Y - Y| ≤ ε * Y + C := by
  obtain ⟨B,hb,h⟩ := (he 2 le_rfl).chebyshev 1
  have ht : ∀ᶠ Y : ℕ in atTop, |theta Y - Y| ≤ ε * Y := by
    filter_upwards [h,(log_top.const_mul_atTop hε).eventually (eventually_ge_atTop B),
      log_top.eventually (eventually_gt_atTop 0)] with Y h₁ h₂ h₃
    rw [pow_one] at h₁
    apply le_of_mul_le_mul_right _ h₃
    linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) Y)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  let C := ∑ i ∈ range N, |theta i - i|
  have hc : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C,hc,fun Y => ?_⟩
  rcases lt_or_ge Y N with hY|hY
  · exact (single_le_sum (f:=fun i : ℕ => |theta i - i|)
      (fun _ _ => abs_nonneg _) (mem_range.mpr hY)).trans (le_add_of_nonneg_left (by positivity))
  · exact (hN Y hY).trans (le_add_of_nonneg_right hc)

theorem mertens_linear (he : OrdinaryEH) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℕ, |mertens Y - Real.log Y| ≤ ε * Real.log Y + C := by
  obtain ⟨B,hb,h⟩ := theta_linear he hε
  refine ⟨B+ε+1,by positivity,fun Y => ?_⟩
  have hh := abel_dom h Y
  rw [abel_theta,abel_affine] at hh
  obtain ⟨ha,hb'⟩ := harmNum_bounds Y
  refine (abs_sub_le _ (harmNum Y) _).trans ?_
  rw [abs_of_nonneg (sub_nonneg.mpr ha)]
  unfold logOne at hb'
  linarith only [hb',hh,mul_le_mul_of_nonneg_left hb' hε.le]

theorem mertens_log (he : OrdinaryEH) :
    Tendsto (fun Y : ℕ => mertens Y/Real.log Y) atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨B,_,h⟩ := mertens_linear he (half_pos hε)
  filter_upwards [log_top.eventually (eventually_gt_atTop 0),
    (log_top.const_mul_atTop (half_pos hε)).eventually (eventually_gt_atTop B)] with Y hl hb
  rw [Real.dist_eq,div_sub_one hl.ne',abs_div,abs_of_pos hl,div_lt_iff₀ hl]
  linarith only [h Y,hb]

#print axioms mertens_log
end EHReflect.Arithmetic
