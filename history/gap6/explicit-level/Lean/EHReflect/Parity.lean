import EHReflect.SwitchDensity

/-! Quantitative propagation from two forward orientations to both switched columns. -/
noncomputable section
namespace EHReflect.Path
open Moments Moments.Completion MeasureTheory Filter Set

variable {m : ℕ} {A M : ℝ} {a c : Parts → ℝ}

theorem budget_nn (h : 0 ≤ A) : 0 ≤ budget A := by unfold budget; positivity

theorem forward_estimates (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A) :
    Almost (fun t => |error (signed M a) t| ≤ budget A) ∧
    Almost (fun t => |error (error (signed M a)) t| ≤ budget A*width m) := by
  have h := width_pos hm
  simpa using ha.budget_kernel h le_rfl hA (le_refl 1) (by positivity)

theorem forward_odd (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A) (hn : a [1] = 0)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Odd w.length) :
    |integralMom a w| ≤ 16*(grade w:ℝ)^4*budget A*rad m := by
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := interior_explicit (signed_all ha.basic M) (signed_sym ha.symm M)
    (width_pos hm) (width_one hm) (budget_nn hA) h₁ h₂ hlen hpos
  rw [← odd_moment ha.basic M hlen ho,hn,sub_zero] at h
  have hu : √(width m) ≤ rad m := by
    rw [sqrt_width hm]
    exact (pow_le_pow_of_le_one (rad_pos hm).le (rad_one hm) (show 1 ≤ 32 by decide)).trans_eq
      (pow_one _)
  exact h.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (by positivity) (budget_nn hA)))

theorem switch_first (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A) (h₃ : ∀ᵐ t ∂simplex 2 1, a t = 0)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m)) :
    |2*M-c [1]| ≤ 2500*budget A*rad m := by
  have hp := band_pos hm
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := normalized_endpoint hm (signed_all ha.basic M) (signed_sym ha.symm M) (budget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hp (band_limit hm)).1
  rw [exact_switch_density ha.basic ha.symm M h₃ hp (by linarith [band_limit hm]),← hs,
    ← sub_mul,mul_div_cancel_right₀ _ hj.ne',abs_sub_comm] at h
  exact h

theorem switched_even (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A) (h₃ : ∀ᵐ t ∂simplex 2 1, a t = 0)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m))
    (hc : Completion c M (width m) (2*band m) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length) :
    |integralMom c w| ≤ (16*(grade w:ℝ)^4+2500)*budget A*rad m := by
  obtain ⟨h₁,h₂⟩ := hc.budget_kernel (width_pos hm) (mul_nonneg (by norm_num) (band_pos hm).le)
    hA (ratio_one hm) (by rw [scaled_width hm])
  have h := switched_moment hm (signed_all hc.basic M) (signed_sym hc.symm M)
    (budget_nn hA) h₁ h₂ hlen hpos
  rw [← even_moment hc.basic M hlen ho] at h
  have hh := switch_first hm hA ha h₃ hs
  have hu := abs_add_le (integralMom c w - (2*M-c [1])) (2*M-c [1])
  rw [sub_add_cancel] at hu
  linarith only [h,hh,hu]

#print axioms forward_odd
#print axioms switch_first
#print axioms switched_even
end EHReflect.Path
