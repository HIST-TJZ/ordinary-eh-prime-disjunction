import EHReflect.BalanceEndpoint

/-! Keep the much faster bulk power separate from the endpoint cost. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Moments.Completion Set Path

variable {a c : Parts → ℝ} {d M A : ℝ} {m : ℕ}

theorem balanced_one (hD : Depth m) (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m)) :
    2*M-c [1] ≤ 2500*budget A*charge*rad m^7 + (∫ l, a l ∂simplex 2 1)/switchWindow (band m) := by
  have hp := band_pos hm
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := hD.endpoint hm (signed_all ha.basic M) (signed_sym ha.symm M) (budget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hp (band_limit hm)).1
  have hz := switch_defect ha.basic ha.symm ha.positive M hp (by linarith [band_limit hm])
  rw [← hs] at hz
  have hn := (le_div_iff₀ hj).mp (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith only [hz,hn]

theorem balanced_bound (hD : Depth m) (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m))
    (hc : Completion c M (width m) (2*band m) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length) :
    integralMom c w ≤ 16*(grade w:ℝ)^4*budget A*charge*rad m^36 + 2500*budget A*charge*rad m^7 +
      (∫ l, a l ∂simplex 2 1)/switchWindow (band m) := by
  obtain ⟨h₁,h₂⟩ := hc.budget_kernel (width_pos hm) (mul_nonneg (by norm_num) (band_pos hm).le)
    hA (ratio_one hm) (by rw [scaled_width hm])
  have h := hD.interior hm (signed_all hc.basic M) (signed_sym hc.symm M)
    (budget_nn hA) h₁ h₂ hlen hpos
  rw [← even_moment hc.basic M hlen ho] at h
  have hh := balanced_one hD hm hA ha hs
  linarith only [(abs_le.mp h).2,hh]

#print axioms balanced_one
#print axioms balanced_bound
end EHReflect.Resolution
