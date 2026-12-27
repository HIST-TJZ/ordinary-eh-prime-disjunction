import EHReflect.FractionSquare

/-! A bounded density on the compact parameter interval, using reflection about its midpoint. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem wtPair (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : 1 ≤ wt r + wt (1-r) := by
  have he : denom (1-r) = denom r := by unfold denom;rw [sub_sub_cancel,add_comm]
  have h₁ := pow_le_pow_of_le_one hr.1 hr.2 (by decide : 2 ≤ 4)
  have h₂ := pow_le_pow_of_le_one (sub_nonneg.mpr hr.2) (sub_le_self _ hr.1) (by decide : 2 ≤ 4)
  rw [wt,wt,he,sub_sub_cancel,← add_div,one_le_div (denomPos _)]
  unfold denom
  linarith only [h₁,h₂]

theorem halfMass : 1/2 ≤ Z := by
  have h₀ : Continuous (fun r : ℝ => wt (1-r)) := wtCont.comp (continuous_const.sub continuous_id')
  have hi := wtCont.intervalIntegrable (μ:=volume) 0 1
  have hi' := h₀.intervalIntegrable (μ:=volume) 0 1
  have hl := intervalIntegral.integral_mono_on (by norm_num : (0:ℝ) ≤ 1)
    (continuous_const.intervalIntegrable _ _) (hi.add hi') wtPair
  rw [intervalIntegral.integral_add hi hi',intervalIntegral.integral_comp_sub_left,
    sub_zero,sub_self,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hl
  unfold Z
  linarith only [hl]

theorem wtUpper (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : wt r ≤ 4 := by
  rw [wt,div_le_iff₀ (denomPos r)]
  rcases le_total r (1/2) with h|h
  · have hd := mul_le_mul_of_nonneg_right
      (show 1/4 ≤ (1-r)^2 by nlinarith only [h,sq_nonneg (1/2-r)]) (sq_nonneg (1-r))
    unfold denom
    linarith only [hd,show 0 ≤ r^4 by positivity]
  · have h₁ : (1-r)^2 ≤ 1/4 := by nlinarith [hr.2]
    have h₂ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) h 4
    unfold denom
    linarith only [h₁,h₂,show 0 ≤ (1-r)^4 by positivity]

theorem pdfUpper (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) : pdf r ≤ 8 :=
  (div_le_iff₀ Zpos).mpr (by linarith only [halfMass,wtUpper r hr])

#print axioms wtPair
#print axioms halfMass
#print axioms wtUpper
#print axioms pdfUpper
end EHReflect.Fractional
