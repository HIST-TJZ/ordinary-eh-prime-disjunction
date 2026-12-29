import EHReflect.K91TaperEnergy
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff
theorem trim_antitone91 : Antitone trim91 := by
  intro x y h
  apply Arithmetic.Hybrid91.taper_anti
  unfold trimArg91
  linarith only [h]

theorem trim_d_nonpos91 (t : ℝ) : deriv trim91 t≤0 := by
  rw [(trim_hd91 t).deriv,Arithmetic.Hybrid91.taper_d]
  apply mul_nonpos_of_nonpos_of_nonneg _ (by norm_num)
  change (∫ u,Resolution.BaseBump224.κ u*Arithmetic.Hybrid91.rawD (trimArg91 t-u))≤0
  apply integral_nonpos
  intro u
  apply mul_nonpos_of_nonneg_of_nonpos (Resolution.BaseBump224.κ_nn _)
  let x := trimArg91 t-u
  change Arithmetic.Hybrid91.rawD x≤0
  by_cases h : x≤Arithmetic.Hybrid91.left
  · rw [Arithmetic.Hybrid91.rawD_zero_left h]
  by_cases h' : Arithmetic.Hybrid91.right≤x
  · rw [Arithmetic.Hybrid91.rawD_zero_right h']
  rw [Arithmetic.Hybrid91.rawD_middle ⟨(lt_of_not_ge h).le,(lt_of_not_ge h').le⟩]
  unfold Arithmetic.Hybrid91.taperP1
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))
    Arithmetic.Hybrid91.span_pos.le

theorem broadH_dboundSharp91 {t : ℝ} (ht : 1/5≤t) : |deriv broadH91 t|≤65*broadG91 t := by
  have hh : broadHi91≤t := (by norm_num [broadHi91] : broadHi91≤1/5).trans ht
  rw [broadH_d91,broadK91,broadMixed_zero91 hh,sub_zero,broadKPrime_hi91 hh]
  have h0 := trim_bounds91 t
  have hD := trim_d_nonpos91 t
  have hD' := trim_d91 t
  rw [abs_of_nonpos hD] at hD'
  have hG : 0≤broadG91 t := (Real.exp_pos _).le
  rw [abs_le]
  have h1 := mul_le_mul_of_nonneg_right hD' hG
  have h2 := mul_le_mul_of_nonneg_right (show 1-trim91 t≤1 by linarith only [h0.1]) hG
  have h3 := mul_nonneg (sub_nonneg.mpr h0.2) hG
  have h4 := mul_nonneg (neg_nonneg.mpr hD) hG
  constructor <;> nlinarith only [h1,h2,h3,h4]

theorem broadHEnergySharp91 : (∫ t in (0:ℝ)..1,(deriv broadH91 t)^2)≤167/10^12 :=
  (broadH_energy_bound91 (broadH_smooth91.continuous_deriv (by simp))
    (fun _ ht=>broadH_dzero91 ht) (fun _ ht=>broadH_dboundSharp91 ht)).trans (by norm_num)
#print axioms broadHEnergySharp91
end EHReflect
