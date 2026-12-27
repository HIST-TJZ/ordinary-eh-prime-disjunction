import EHReflect.K497GridUnit
import EHReflect.K497CorrectedCosts
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set Finset MeasureTheory Radius Weighted
set_option maxHeartbeats 2000000
theorem broad_D2_energy : (∫ x in (0:ℝ)..1,(D 2 broad x)^2)≤(12455:ℝ)/100 := by
  change EHReflect.energy 1 (deriv (deriv broad))≤_
  unfold broad
  rw [profile_energy_exact (by norm_num : (0:ℝ)<1/2)]
  exact (mul_le_mul_of_nonneg_left (turn_range_bound (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
theorem narrow_D2_energy : (∫ x in (0:ℝ)..1,(D 2 narrow x)^2)≤(4982:ℝ)/10 := by
  change EHReflect.energy 1 (deriv (deriv narrow))≤_
  unfold narrow
  rw [profile_energy_exact (by norm_num : (0:ℝ)<1/8)]
  exact (mul_le_mul_of_nonneg_left (turn_range_bound (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
theorem reflect_D2_energy : (∫ x in (0:ℝ)..1,(D 2 reflect x)^2)≤(2491:ℝ)/10 := by
  have h (x : ℝ) : (D 2 reflect x)^2=(1/4:ℝ)*((D 2 narrow x)^2+(D 2 narrow (1-x))^2) := by
    rw [reflectD_high (by decide : 2≤2)]
    norm_num
    rcases le_total x (1/2:ℝ) with hx|hx
    · rw [high_narrow_zero (by decide : 2≤2) (show 1/2≤1-x by linarith)]
      ring
    · rw [high_narrow_zero (by decide : 2≤2) hx]
      ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    (((towerCont narrowTower 2).pow 2).intervalIntegrable 0 1)
    ((show Continuous (fun x=>(D 2 narrow (1-x))^2) from ((towerCont narrowTower 2).comp (continuous_const.sub continuous_id)).pow 2).intervalIntegrable 0 1)]
  have hflip : (∫ x in (0:ℝ)..1,(D 2 narrow (1-x))^2)=∫ x in (0:ℝ)..1,(D 2 narrow x)^2 := by
    simpa using intervalIntegral.integral_comp_sub_left (f:=fun x=>(D 2 narrow x)^2) (a:=0) (b:=1) 1
  rw [hflip]
  linarith only [narrow_D2_energy]

theorem energy_perturb {g h : ℝ→ℝ} (hg : Continuous g) (hh : Continuous h)
    {C B t : ℝ} (ht : 0<t)
    (hC : ∀ x∈Icc (0:ℝ) 1, |h x-g x|≤C)
    (hB : (∫ x in (0:ℝ)..1,(g x)^2)≤B) :
    (∫ x in (0:ℝ)..1,(h x)^2)≤(1+t)*B+(1+1/t)*C^2 := by
  have hc := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
    ((hh.pow 2).intervalIntegrable 0 1)
    ((continuous_const.mul (hg.pow 2)).add continuous_const |>.intervalIntegrable 0 1)
    (fun x hx=>show (h x)^2≤(1+t)*(g x)^2+(1+1/t)*C^2 from by
      have he := (pow_le_pow_left₀ (abs_nonneg _) (hC x hx) 2)
      rw [sq_abs] at he
      have hsq := sq_nonneg (t*g x-(h x-g x))
      apply le_of_mul_le_mul_left _ ht
      field_simp
      nlinarith only [hsq,mul_le_mul_of_nonneg_left he (by linarith : 0≤1+t)])
  rw [intervalIntegral.integral_add ((continuous_const.mul (hg.pow 2) : Continuous (fun x=>(1+t)*(g x)^2)).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1),intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hc
  norm_num at hc
  rw [one_div]
  exact hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB (show 0≤1+t by linarith)) _)
theorem broad_corrected_energy :
    (∫ x in (0:ℝ)..1,(D 2 (corrFn D497 10 broad) x)^2)≤125 :=
  (energy_perturb (towerCont broadTower 2) (towerCont (corrTower broadTower D497 10) 2)
    (show (0:ℝ)<1/1000 by norm_num) (fun x hx=>broad_corr_error hx) broad_D2_energy).trans (by norm_num)
theorem reflect_corrected_energy :
    (∫ x in (0:ℝ)..1,(D 2 (corrFn D497 11 reflect) x)^2)≤256 :=
  (energy_perturb (towerCont reflectTower 2) (towerCont (corrTower reflectTower D497 11) 2)
    (show (0:ℝ)<13/1000 by norm_num) (fun x hx=>reflect_corr_error hx) reflect_D2_energy).trans (by norm_num)

theorem broad_unit_closed :
    (R497:ℝ)*D497*(∑ n∈ranks 168,unitMass (n+1) D497 (coeffs D497 10 broad))≤(123:ℝ)/1000 := by
  have h := sampled_unit_energy (D:=D497) (by decide) (corrTower broadTower D497 10) 168
  rw [corrSample] at h
  have h' := h.trans (div_le_div_of_nonneg_right broad_corrected_energy (by positivity))
  norm_num [D497,R497] at h' ⊢
  linarith only [h']
theorem reflect_unit_closed :
    (R497:ℝ)*D497*(∑ n∈ranks 168,unitMass (n+1) D497 (coeffs D497 11 reflect))≤(251:ℝ)/1000 := by
  have h := sampled_unit_energy (D:=D497) (by decide) (corrTower reflectTower D497 11) 168
  rw [corrSample] at h
  have h' := h.trans (div_le_div_of_nonneg_right reflect_corrected_energy (by positivity))
  norm_num [D497,R497] at h' ⊢
  linarith only [h']
#print axioms broad_unit_closed
#print axioms reflect_unit_closed
end EHReflect.Resolution.K497
