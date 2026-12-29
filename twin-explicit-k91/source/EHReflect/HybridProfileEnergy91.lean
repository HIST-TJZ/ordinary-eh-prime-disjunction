import EHReflect.HybridEnergyCaps91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology Short
open scoped ContDiff Interval

theorem Hj_cont {j : ℕ} (hj : j≤3) : Continuous (Hj j) := by
  have h20 : Integrable (rawComp 20 j) := by
    rw [comp_raw_eq];simpa using (EHReflect.Resolution.K91.rawComp_int (lam:=20) (Or.inl rfl) hj).1
  have h40 : Integrable (rawComp 40 j) := by
    rw [comp_raw_eq];simpa using (EHReflect.Resolution.K91.rawComp_int (lam:=40) (Or.inr rfl) hj).1
  exact (continuous_const.mul (compD_cont hj h20)).sub (compD_cont hj h40)

theorem Hj_interval {j : ℕ} (hj : j≤3) : (∫ x in (0:ℝ)..1,(Hj j x)^2)≤Hcap j := by
  have h := Hcap_energy hj
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact (setIntegral_le_integral h.1 (Eventually.of_forall fun x=>sq_nonneg (Hj j x))).trans h.2

theorem energy_add_interval {f g : ℝ→ℝ} {A B : ℝ}
    (hA : 0<A) (hB : 0<B)
    (hf : Continuous f) (hg : Continuous g)
    (ha : (∫ x in (0:ℝ)..1,(f x)^2)≤A^2) (hb : (∫ x in (0:ℝ)..1,(g x)^2)≤B^2) :
    (∫ x in (0:ℝ)..1,(f x+g x)^2)≤(A+B)^2 := by
  have hpt (x : ℝ) : (f x+g x)^2≤(A+B)*((f x)^2/A+(g x)^2/B) := by
    apply (mul_le_mul_right (mul_pos hA hB)).mp
    have hsq := sq_nonneg (B*f x-A*g x)
    field_simp [hA.ne',hB.ne']
    nlinarith only [hsq]
  calc
    _ ≤ ∫ x in (0:ℝ)..1,(A+B)*((f x)^2/A+(g x)^2/B) :=
      intervalIntegral.integral_mono_on zero_le_one ((hf.add hg).pow 2 |>.intervalIntegrable (μ:=volume) _ _)
        (continuous_const.mul (((hf.pow 2).div_const _).add ((hg.pow 2).div_const _)) |>.intervalIntegrable _ _)
        (fun x _=>hpt x)
    _ = (A+B)*((∫ x in (0:ℝ)..1,(f x)^2)/A+(∫ x in (0:ℝ)..1,(g x)^2)/B) := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add ((hf.pow 2).div_const _ |>.intervalIntegrable _ _)
        ((hg.pow 2).div_const _ |>.intervalIntegrable _ _),intervalIntegral.integral_div,intervalIntegral.integral_div]
    _ ≤ _ := by
      have h₁ := div_le_div_of_nonneg_right ha hA.le
      have h₂ := div_le_div_of_nonneg_right hb hB.le
      have h₃ : A^2/A=A := by field_simp;ring
      have h₄ : B^2/B=B := by field_simp;ring
      rw [h₃] at h₁
      rw [h₄] at h₂
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (show 0≤A+B by positivity)]

theorem profile_energy1 : energy497 profile≤6666668/1000000 := by
  unfold energy497
  have he : (∫ x in (0:ℝ)..1,(deriv profile x)^2)=(∫ x in (0:ℝ)..1,(G1 x+Hj 1 x)^2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun x hx=>by rw [profile_d_eq hx.1])
  rw [he]
  have hG : Continuous G1 := by unfold G1;exact continuous_const.mul ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have h1 : (∫ x in (0:ℝ)..1,(G1 x)^2)≤(2581989/1000000:ℝ)^2 := G1_energy_bound.trans (by norm_num)
  have h2 : (∫ x in (0:ℝ)..1,(Hj 1 x)^2)≤(56551/10^12:ℝ)^2 := (Hj_interval (by decide : (1:ℕ)≤3)).trans (by norm_num [Hcap])
  exact (energy_add_interval (by norm_num) (by norm_num) hG (Hj_cont (by decide)) h1 h2).trans (by norm_num)

theorem profile_energy2 : DirectMark224.cumulative (deriv (deriv profile)) 1≤5333334/1000 := by
  unfold DirectMark224.cumulative
  have he : (∫ x in (0:ℝ)..1,(deriv (deriv profile) x)^2)=(∫ x in (0:ℝ)..1,(G2 x+Hj 2 x)^2) := by
    rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_congr_fun measurableSet_Ioc (fun x hx=>by rw [profile_dd_eq hx.1])
  rw [he]
  have hG : Continuous G2 := by unfold G2;exact (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).sub (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have h1 : (∫ x in (0:ℝ)..1,(G2 x)^2)≤(73029675/1000000:ℝ)^2 := G2_energy_bound.trans (by norm_num)
  have h2 : (∫ x in (0:ℝ)..1,(Hj 2 x)^2)≤(201793/10^11:ℝ)^2 := (Hj_interval (by decide : (2:ℕ)≤3)).trans (by norm_num [Hcap])
  exact (energy_add_interval (by norm_num) (by norm_num) hG (Hj_cont (by decide)) h1 h2).trans (by norm_num)

#print axioms profile_energy1
#print axioms profile_energy2
end EHReflect.Arithmetic.Hybrid91
