import EHReflect.QuantBranch

/-! Signed endpoint budget with a nonzero three-part defect. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Moments.Completion Set Path

variable {a c : Parts → ℝ} {d M A : ℝ} {m : ℕ}

theorem switch_defect (ha : AllTests a) (hs : SymmetricTest a)
    (hp : Almost (fun t => 0 ≤ a t)) (M : ℝ) (hd : 0 < d) (hu : 2*d ≤ 1) :
    (∫ x in d..2*d, error (signed M a) [x,1-x] - error (signed M a) [1-x,x]) ≤
      switchMoment a d - 2*M*switchWindow d + ∫ l, a l ∂simplex 2 1 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := branch_patch ha hp hd hu
  have h₀ : IntervalIntegrable (fun x : ℝ => 2*M*(1-2*x)) volume d (2*d) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  have hm := switchMoment_int ha hd hu
  rw [switchMoment,← switchWindow_eq,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hm h₀]
  have he := intervalIntegral.integral_add ((hm.sub h₀).sub h₁) h₂
  rw [intervalIntegral.integral_sub (hm.sub h₀) h₁] at he
  refine le_trans (le_of_eq (Eq.trans ?_ he)) ?_
  · apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith : d ≤ 2*d)] at hx
    exact column_error ha hs M ⟨hd.le.trans hx.1,hx.2.trans hu⟩
  exact add_le_add (sub_le_self _ h₃) h₄

theorem switch_one (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m)) :
    2*M-c [1] ≤ 2500*budget A*rad m + (∫ l, a l ∂simplex 2 1)/switchWindow (band m) := by
  have hp := band_pos hm
  obtain ⟨h₁,h₂⟩ := forward_estimates hm hA ha
  have h := normalized_endpoint hm (signed_all ha.basic M) (signed_sym ha.symm M) (budget_nn hA) h₁ h₂
  have hj := (switchWindow_bounds hp (band_limit hm)).1
  have hz := switch_defect ha.basic ha.symm ha.positive M hp (by linarith [band_limit hm])
  rw [← hs] at hz
  have hn := (le_div_iff₀ hj).mp (abs_le.mp h).1
  apply le_of_mul_le_mul_right _ hj
  rw [add_mul,div_mul_cancel₀ _ hj.ne']
  linarith only [hz,hn]

theorem switch_bound (hm : 2 ≤ m) (hA : 0 ≤ A)
    (ha : Completion a M (width m) 0 A)
    (hs : c [1]*switchWindow (band m) = switchMoment a (band m))
    (hc : Completion c M (width m) (2*band m) A)
    {w : Word} (hlen : 0 < w.length) (hpos : 0 ∉ w) (ho : Even w.length) :
    integralMom c w ≤ (16*(grade w:ℝ)^4+2500)*budget A*rad m +
      (∫ l, a l ∂simplex 2 1)/switchWindow (band m) := by
  obtain ⟨h₁,h₂⟩ := hc.budget_kernel (width_pos hm) (mul_nonneg (by norm_num) (band_pos hm).le)
    hA (ratio_one hm) (by rw [scaled_width hm])
  have h := switched_moment hm (signed_all hc.basic M) (signed_sym hc.symm M)
    (budget_nn hA) h₁ h₂ hlen hpos
  rw [← even_moment hc.basic M hlen ho] at h
  have hh := switch_one hm hA ha hs
  linarith only [(abs_le.mp h).2,hh]

#print axioms switch_defect
#print axioms switch_bound
end EHReflect.Resolution
