import EHReflect.K91TaperActual
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral Finset
open scoped ContDiff
set_option maxRecDepth 10000

theorem exp13Cert91 : (442400:ℚ)≤∑ k∈range 35,(13:ℚ)^k/k.factorial := by decide +kernel

theorem broadG_small91 : broadG91 (1/5)≤1/442400 := by
  have hs : HasSum (fun k:ℕ=>(13:ℝ)^k/k.factorial) (Real.exp 13) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp ℝ _
  have H := hs.summable.sum_le_tsum (range 35) (fun k _=>by positivity)
  rw [hs.tsum_eq] at H
  have hc := (Rat.cast_le (K:=ℝ)).mpr exp13Cert91
  have hc' : (442400:ℝ)≤∑ k∈range 35,(13:ℝ)^k/k.factorial := by
    simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_sum,Rat.cast_natCast] using hc
  unfold broadG91
  rw [show -65*(1/5:ℝ)= -13 by norm_num,Real.exp_neg,inv_eq_one_div]
  exact (div_le_div_iff₀ (Real.exp_pos _) (by norm_num)).mpr (by linarith only [hc'.trans H])

theorem broadH_energy_bound91 {F : ℝ→ℝ} (hF : Continuous F) {C : ℝ}
    (hz : ∀ t,t≤1/5→F t=0) (hB : ∀ t,1/5≤t→|F t|≤C*broadG91 t) :
    (∫ t in (0:ℝ)..1,F t^2)≤C^2/(442400^2*130) := by
  have h0 : (∫ t in (0:ℝ)..1/5,F t^2)=0 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    rw [hz t ht.2,zero_pow (by decide : 2≠0)]
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hF.pow 2).intervalIntegrable (μ:=volume) 0 (1/5))
    ((hF.pow 2).intervalIntegrable (μ:=volume) (1/5) 1)
  rw [h0,zero_add] at hsplit
  rw [← hsplit]
  have hG : Continuous broadG91 := by unfold broadG91;fun_prop
  have H := intervalIntegral.integral_mono_on (show (1/5:ℝ)≤1 by norm_num)
    ((hF.pow 2).intervalIntegrable (μ:=volume) _ _)
    ((continuous_const.mul (hG.pow 2)).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc (1/5:ℝ) 1,F t^2≤C^2*broadG91 t^2 from by
      intro t ht
      simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg (F t)) (hB t ht.1) 2)
  rw [intervalIntegral.integral_const_mul] at H
  have hE := pow_le_pow_left₀ (Real.exp_pos _).le broadG_small91 2
  have hH := mul_le_mul_of_nonneg_left ((broadExpSqIntegral91 (a:=1/5) (b:=1) (by norm_num)).trans
    (div_le_div_of_nonneg_right hE (by norm_num))) (sq_nonneg C)
  exact H.trans (hH.trans_eq (by ring))

theorem broadHEnergy1_91 : (∫ t in (0:ℝ)..1,(deriv broadH91 t)^2)≤44/10^11 :=
  (broadH_energy_bound91 (broadH_smooth91.continuous_deriv (by simp))
    (fun _ ht=>broadH_dzero91 ht) (fun _ ht=>broadH_dbound91 ht)).trans (by norm_num)

theorem broadHEnergy2_91 : (∫ t in (0:ℝ)..1,(deriv (deriv broadH91) t)^2)≤59/10^7 :=
  (broadH_energy_bound91 (((contDiff_infty_iff_deriv.mp broadH_smooth91).2).continuous_deriv (by simp))
    (fun _ ht=>broadH_ddzero91 ht) (fun _ ht=>broadH_ddbound91 ht)).trans (by norm_num)

theorem energy_sub_young91 {F G : ℝ→ℝ} (hF : Continuous F) (hG : Continuous G)
    {ε A B : ℝ} (he : 0<ε)
    (hA : (∫ t in (0:ℝ)..1,F t^2)≤A) (hB : (∫ t in (0:ℝ)..1,G t^2)≤B) :
    (∫ t in (0:ℝ)..1,(F t-G t)^2)≤(1+ε)*A+(1+1/ε)*B := by
  have h₁ : Continuous (fun t=>(1+ε)*F t^2) := continuous_const.mul (hF.pow 2)
  have h₂ : Continuous (fun t=>(1+1/ε)*G t^2) := continuous_const.mul (hG.pow 2)
  have H := intervalIntegral.integral_mono_on (show (0:ℝ)≤1 by norm_num)
    (((hF.sub hG).pow 2).intervalIntegrable (μ:=volume) _ _)
    ((h₁.add h₂).intervalIntegrable (μ:=volume) _ _)
    (show ∀ t∈Icc (0:ℝ) 1,(F t-G t)^2≤(1+ε)*F t^2+(1+1/ε)*G t^2 from by
      intro t ht
      apply (mul_le_mul_left he).mp
      field_simp [he.ne']
      nlinarith only [sq_nonneg (ε*F t+G t)])
  rw [intervalIntegral.integral_add (h₁.intervalIntegrable (μ:=volume) _ _)
    (h₂.intervalIntegrable (μ:=volume) _ _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  exact H.trans (add_le_add (mul_le_mul_of_nonneg_left hA (by positivity)) (mul_le_mul_of_nonneg_left hB (by positivity)))

theorem broadK0_d91 : deriv broadK091=fun t=>deriv broadK91 t-deriv broadH91 t := by
  funext t
  have he : broadK091=(fun t=>broadK91 t-broadH91 t) := by funext x;unfold broadH91;ring
  rw [he]
  exact (((broadKsmooth91.differentiable (by simp) t).hasDerivAt).sub
    ((broadH_smooth91.differentiable (by simp) t).hasDerivAt)).deriv

theorem broadK0_dd91 : deriv (deriv broadK091)=fun t=>deriv (deriv broadK91) t-deriv (deriv broadH91) t := by
  rw [broadK0_d91]
  funext t
  exact (((((contDiff_infty_iff_deriv.mp broadKsmooth91).2).differentiable (by simp) t).hasDerivAt).sub
    ((((contDiff_infty_iff_deriv.mp broadH_smooth91).2).differentiable (by simp) t).hasDerivAt)).deriv

theorem broadK0Energy1_91 : (∫ t in (0:ℝ)..1,(deriv broadK091 t)^2)≤74/10000 := by
  rw [broadK0_d91]
  exact (energy_sub_young91 (broadKsmooth91.continuous_deriv (by simp)) (broadH_smooth91.continuous_deriv (by simp))
    (ε:=1/500) (by norm_num) broadKEnergy1_91 broadHEnergy1_91).trans (by norm_num)

theorem broadK0Energy2_91 : (∫ t in (0:ℝ)..1,(deriv (deriv broadK091) t)^2)≤382/10 := by
  rw [broadK0_dd91]
  exact (energy_sub_young91 (((contDiff_infty_iff_deriv.mp broadKsmooth91).2).continuous_deriv (by simp))
    (((contDiff_infty_iff_deriv.mp broadH_smooth91).2).continuous_deriv (by simp))
    (ε:=1/200) (by norm_num) broadKEnergy2_91 broadHEnergy2_91).trans (by norm_num)
#print axioms broadHEnergy1_91
#print axioms broadHEnergy2_91
#print axioms broadK0Energy1_91
#print axioms broadK0Energy2_91
end EHReflect
