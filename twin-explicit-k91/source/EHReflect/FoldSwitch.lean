import EHReflect.FoldWindow

/-! Separate the loss in the switched density from the width used by its sieve. -/
noncomputable section
namespace EHReflect.Resolution.Contraction
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Moments.Completion
open Separate (liftWidth)

variable {a c : Parts → ℝ} {M A : ℝ} {m z I : ℕ}

theorem bridge (hD : Depth (2^m)) (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hrat : 50*z+2*I=64*m) (hA : 0 ≤ A)
    (ha : Completion a M (width (2^m)) 0 A)
    (hs : c [1]*switchWindow (band (2^z)) = switchMoment a (band (2^z))) :
    2*M-c [1] ≤ 4*budget A*charge^2*(Four.dy I)^2 + (∫ l, a l ∂simplex 2 1)/switchWindow (band (2^z)) := by
  have hp := band_pos (pairGe hz)
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := endpoint hD hm hz hrat (signed_all ha.basic M) (signed_sym ha.symm M) (budget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hp (band_limit (pairGe hz))).1
  have hz := switch_defect ha.basic ha.symm ha.positive M hp (by linarith [band_limit (pairGe hz)])
  rw [← hs] at hz
  have hn := (le_div_iff₀ hj).mp (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith only [hz,hn]

theorem joined (hD : Depth (2^m)) (hm : 2 ≤ (2:ℕ)^m) (hz : 1 ≤ z)
    (hrat : 50*z+2*I=64*m) (hA : 0 ≤ A)
    (ha : Completion a M (width (2^m)) 0 A)
    (hs : c [1]*switchWindow (band (2^z)) = switchMoment a (band (2^z)))
    (hc : Completion c M (width (2^m)) (2*band (2^z)) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length) :
    integralMom c w ≤ 4*(grade w:ℝ)^4*budget A*charge*((band (2^z))^2/width (2^m)) + 4*budget A*charge^2*(Four.dy I)^2 +
      (∫ l, a l ∂simplex 2 1)/switchWindow (band (2^z)) := by
  obtain ⟨h₁,h₂⟩ := hc.budget_kernel (width_pos hm) (mul_nonneg (by norm_num) (band_pos (pairGe hz)).le)
    hA ((one_le_div (width_pos hm)).mpr (liftWidth hrat hz))
    (by rw [mul_div_cancel₀ _ (width_pos hm).ne'])
  have h := hD.integral hm (signed_all hc.basic M) (signed_sym hc.symm M)
    (mul_nonneg (budget_nn hA) (sq_nonneg _)) h₁ h₂ hlen hpos
  rw [← even_moment hc.basic M hlen ho] at h
  have hcost := (abs_le.mp h).2
  have hh := bridge hD hm hz hrat hA ha hs
  rw [div_pow] at hcost
  have heq : (band (2^z))^2 / (width (2^m))^2 * width (2^m) = (band (2^z))^2/width (2^m) := by
    have := width_pos hm
    field_simp
    ring
  rw [mul_assoc charge, mul_assoc (budget A),heq] at hcost
  linarith only [hcost,hh]

#print axioms bridge
#print axioms joined
end EHReflect.Resolution.Contraction
