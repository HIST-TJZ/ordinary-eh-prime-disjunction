import EHReflect.K91BroadEnergyIntegral
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

theorem broadG_energy91 :
    (∫ t in (0:ℝ)..1,broadG91 t^2)≤1/130 := by
  simpa [broadG91] using broadExpSqIntegral91 (a:=0) (b:=1) (by norm_num)

theorem broadEnergy1_91 :
    (∫ t in (0:ℝ)..1,(deriv broadMixed91 t)^2)≤326/10 := by
  have hF := broadMixed_smooth91.continuous_deriv (by simp)
  have hG : Continuous broadG91 := by unfold broadG91;fun_prop
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num)
    ((hF.pow 2).intervalIntegrable (μ:=volume) _ _)
    ((continuous_const.mul (hG.pow 2)).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc (0:ℝ) 1,(deriv broadMixed91 t)^2≤65^2*broadG91 t^2 from by
      intro t ht
      rw [broad_deriv91]
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀
        (abs_nonneg (broadPrime91 t)) (broadPrime_bound91 ht.1) 2)
  rw [intervalIntegral.integral_const_mul] at H
  have h := mul_le_mul_of_nonneg_left broadG_energy91 (show (0:ℝ)≤65^2 by norm_num)
  nlinarith only [H,h]

theorem broadEnergy2_91 :
    (∫ t in (0:ℝ)..1,(deriv (deriv broadMixed91) t)^2)≤142000 := by
  have hF := ((contDiff_infty_iff_deriv.mp broadMixed_smooth91).2).continuous_deriv (by simp)
  have hK := ((contDiff_infty_iff_deriv.mp broadKsmooth91).2).continuous_deriv (by simp)
  have hG : Continuous broadG91 := by unfold broadG91;fun_prop
  have h₁ : Continuous (fun t=> (61/60:ℝ)*65^4*broadG91 t^2) := continuous_const.mul (hG.pow 2)
  have h₂ : Continuous (fun t=> 61*(deriv (deriv broadK91) t)^2) := continuous_const.mul (hK.pow 2)
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num)
    ((hF.pow 2).intervalIntegrable (μ:=volume) _ _)
    ((h₁.add h₂).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc (0:ℝ) 1,(deriv (deriv broadMixed91) t)^2≤
      (61/60)*65^4*broadG91 t^2+61*(deriv (deriv broadK91) t)^2 from by
      intro t ht
      rw [broad_deriv291]
      have h := broadK_deriv291 t
      have he : broadDouble91 t=65^2*broadG91 t-deriv (deriv broadK91) t := by rw [h];unfold broadDouble91;ring
      rw [he]
      nlinarith only [sq_nonneg (65^2*broadG91 t+60*deriv (deriv broadK91) t)])
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable (μ:=volume) _ _)
    (h₂.intervalIntegrable (μ:=volume) _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  have h₃ := mul_le_mul_of_nonneg_left broadG_energy91 (show (0:ℝ)≤(61/60)*65^4 by norm_num)
  have h₄ := mul_le_mul_of_nonneg_left broadKEnergy2_91 (show (0:ℝ)≤61 by norm_num)
  nlinarith only [H,h₃,h₄]
#print axioms broadEnergy1_91
#print axioms broadEnergy2_91
end EHReflect
