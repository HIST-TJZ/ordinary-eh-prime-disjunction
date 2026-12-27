import EHReflect.ColumnBound
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Compact tests determine inequalities between integrable densities,
including inequalities restricted to an open interval of a coordinate. -/
noncomputable section
namespace EHReflect.Limit
open Filter MeasureTheory Set Topology CompactlySupported

theorem compact_dom {μ ν : Measure Parts} [μ.Regular] [ν.OuterRegular]
    (h : ∀ f : C_c(Parts,ℝ), (∀ t, 0 ≤ f t) → (∫ t, f t ∂μ) ≤ ∫ t, f t ∂ν) :
    μ ≤ ν := by
  have he : (μ.restrict univ).map id ≤ ν := by
    refine projection_le continuous_id isOpen_univ ?_
    intro f g hf _ hg _
    exact le_trans (integral_mono
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) hg) (h f hf)
  simpa using he

variable {μ : Measure Parts} {f g : Parts → ℝ}

theorem tilt_finite (hf : Measurable f) (hp : ∀ t, 0 ≤ f t) (hi : Integrable f μ) :
    IsFiniteMeasure (tilt μ f) := by
  rw [← integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0),tilt_integrable hf hp]
  simpa

theorem density_le (hf : Measurable f) (hg : Measurable g) (hf₀ : ∀ t, 0 ≤ f t)
    (hg₀ : ∀ t, 0 ≤ g t) (hi : Integrable f μ) (hj : Integrable g μ)
    (h : ∀ k : C_c(Parts,ℝ), (∀ t, 0 ≤ k t) →
      (∫ t, f t * k t ∂μ) ≤ ∫ t, g t * k t ∂μ) :
    f ≤ᵐ[μ] g := by
  haveI := tilt_finite hf hf₀ hi
  haveI := tilt_finite hg hg₀ hj
  have he : tilt μ f ≤ tilt μ g := by
    apply compact_dom
    intro k hk
    rw [integral_tilt hf hf₀,integral_tilt hg hg₀]
    exact h k hk
  apply ae_le_of_forall_setIntegral_le hi hj
  intro s hs _
  let k : Parts → ℝ := s.indicator (fun _ => 1)
  have hp : 0 ≤ᵐ[tilt μ g] k := Eventually.of_forall
    (indicator_nonneg fun _ _ => zero_le_one)
  have hk : Integrable k (tilt μ g) := (integrable_const _).indicator hs
  have h' := integral_mono_measure he hp hk
  rw [integral_tilt hf hf₀,integral_tilt hg hg₀] at h'
  simpa only [k,← indicator_mul_right, mul_one, integral_indicator hs] using h'

theorem signed_le {n : ℕ} (hf : STest (n+1) f) (hg : STest (n+1) g)
    (h : ∀ k : Parts → ℝ, Continuous k → (∀ t, 0 ≤ k t) →
      (∫ t, f t * k t ∂simplex n 1) ≤ ∫ t, g t * k t ∂simplex n 1) :
    f ≤ᵐ[simplex n 1] g := by
  let b := fun t => |f t| + |g t|
  have hb : STest (n+1) b := hf.abs.add hg.abs
  have h₁ := hf.add hb
  have h₂ := hg.add hb
  have hp (t : Parts) : 0 ≤ f t + b t := by
    unfold b
    linarith [neg_le_abs (f t),abs_nonneg (g t)]
  have hq (t : Parts) : 0 ≤ g t + b t := by
    unfold b
    linarith [neg_le_abs (g t),abs_nonneg (f t)]
  have he : (fun t => f t+b t) ≤ᵐ[simplex n 1] fun t => g t+b t := by
    refine density_le h₁.meas h₂.meas hp hq (h₁.integrable le_rfl) (h₂.integrable le_rfl) ?_
    intro k hk
    have hki := compact_STest k (n+1)
    simp only [add_mul]
    rw [integral_add ((hf.mul hki).integrable le_rfl) ((hb.mul hki).integrable le_rfl),
      integral_add ((hg.mul hki).integrable le_rfl) ((hb.mul hki).integrable le_rfl)]
    exact add_le_add_right (h _ k.continuous hk) _
  exact he.mono fun t ht => le_of_add_le_add_right ht

#print axioms density_le
#print axioms signed_le
end EHReflect.Limit
