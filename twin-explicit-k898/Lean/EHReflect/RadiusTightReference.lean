import EHReflect.RadiusFastReference
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Set Finset
open Four Mirror Weighted Moments
open scoped ContDiff
theorem refRightTight : EHReflect.energy 1 (deriv (approximant 0)) ≤ 3/4 := by
  let g := deriv (approximant 0)
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp (rightRegular 0).smooth).2.continuous
  have ha (x : ℝ) (hx : x≤13/32) : |g x|≤1 := by
    unfold g
    rw [refApproxLinear (by norm_num [width,dy]; exact hx)]
    norm_num
  have hb (x : ℝ) : |g x|≤7/2 := by
    unfold g
    obtain ⟨h1,h2⟩ := refApproxRange 0 x
    exact abs_le.mpr ⟨by linarith only [h1],by linarith only [h2]⟩
  have hc (x : ℝ) (hx : 15/32≤x) : |g x|≤0 := by
    unfold g
    rw [refApproxZero (by norm_num [width,dy]; exact hx)]
    norm_num
  have h1 := interval_sq_bound hg (show (0:ℝ)≤13/32 by norm_num) (fun x hx => ha x hx.2)
  have h2 : (∫ x in (13/32:ℝ)..15/32,(g x)^2) ≤ 21/64 := by
    have hM := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (13/32:ℝ)≤15/32)
      ((hg.pow 2).intervalIntegrable _ _) ((continuous_const.mul hg).intervalIntegrable _ _)
      (fun x _ => by
        obtain ⟨hlo,hhi⟩ := refApproxRange 0 x
        change (g x)^2 ≤ (-7/2:ℝ)*g x
        change -7/2≤g x at hlo
        change g x≤0 at hhi
        nlinarith only [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)])
    rw [intervalIntegral.integral_const_mul] at hM
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (contDiff_infty_iff_deriv.mp (rightRegular 0).smooth).1 x |>.hasDerivAt)
      (hg.intervalIntegrable (13/32) (15/32))
    change (∫ x in (13/32:ℝ)..15/32,g x)=approximant 0 (15/32)-approximant 0 (13/32) at he
    rw [he] at hM
    have hzero : approximant 0 (15/32) = 0 := by
      unfold approximant profile turn location
      norm_num [width,dy,Real.smoothTransition.zero_of_nonpos]
    have hone : approximant 0 (13/32) = 3/32 := by
      unfold approximant profile turn location
      norm_num [width,dy,Real.smoothTransition.one_of_one_le]
    rw [hzero,hone] at hM
    linarith only [hM]
  have h3 := interval_sq_bound hg (show (15/32:ℝ)≤1 by norm_num) (fun x hx => hc x hx.1)
  change (∫ x in (0:ℝ)..1,(g x)^2)≤3/4
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (15/32)) ((hg.pow 2).intervalIntegrable (15/32) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (13/32)) ((hg.pow 2).intervalIntegrable (13/32) (15/32))]
  linarith only [h1,h2,h3]

theorem refLeftTight : EHReflect.energy 1 (deriv (sym 2)) ≤ 3/4 := by
  let g := deriv (sym 2)
  have hg : Continuous g := (contDiff_infty_iff_deriv.mp (leftRegular 2).smooth).2.continuous
  have ha (x : ℝ) (hx : x≤61/128) : |g x|≤1 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤1
    rw [refApproxLinear (n:=2) (x:=x) (by norm_num [width,dy];exact hx),
      refApproxZero (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
  have hb (x : ℝ) : |g x|≤9/4 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤9/4
    obtain ⟨h1,h2⟩ := refApproxRange 2 x
    obtain ⟨h3,h4⟩ := refApproxRange 2 (1-x)
    exact abs_le.mpr ⟨by linarith only [h1,h4],by linarith only [h2,h3]⟩
  have hc (x : ℝ) (hx1 : 63/128≤x) (hx2 : x≤65/128) : |g x|≤1 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤1
    rw [refApproxZero (n:=2) (x:=x) (by norm_num [width,dy];linarith only [hx1]),
      refApproxZero (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
    exact (abs_le.mpr (by norm_num : -(1:ℝ)≤1/2 ∧ (1/2:ℝ)≤1))
  have hd (x : ℝ) (hx : 67/128≤x) : |g x|≤0 := by
    unfold g
    rw [refSymD 2 x]
    change |(1/2:ℝ)*(deriv (approximant 2) x-1-deriv (approximant 2) (1-x))|≤0
    rw [refApproxZero (n:=2) (x:=x) (by norm_num [width,dy];linarith),
      refApproxLinear (n:=2) (x:=1-x) (by norm_num [width,dy];linarith)]
    norm_num
  have h1 := interval_sq_bound hg (show (0:ℝ)≤61/128 by norm_num) (fun x hx => ha x hx.2)
  have h2 := interval_sq_bound hg (show (61/128:ℝ)≤63/128 by norm_num) (fun x _ => hb x)
  have h3 := interval_sq_bound hg (show (63/128:ℝ)≤65/128 by norm_num) (fun x hx => hc x hx.1 hx.2)
  have h4 := interval_sq_bound hg (show (65/128:ℝ)≤67/128 by norm_num) (fun x _ => hb x)
  have h5 := interval_sq_bound hg (show (67/128:ℝ)≤1 by norm_num) (fun x hx => hd x hx.1)
  change (∫ x in (0:ℝ)..1,(g x)^2)≤3/4
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (67/128)) ((hg.pow 2).intervalIntegrable (67/128) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (65/128)) ((hg.pow 2).intervalIntegrable (65/128) (67/128)),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (63/128)) ((hg.pow 2).intervalIntegrable (63/128) (65/128)),
    ← intervalIntegral.integral_add_adjacent_intervals
    ((hg.pow 2).intervalIntegrable 0 (61/128)) ((hg.pow 2).intervalIntegrable (61/128) (63/128))]
  linarith only [h1,h2,h3,h4,h5]


#print axioms refRightTight
#print axioms refLeftTight
end EHReflect.Resolution.Radius
