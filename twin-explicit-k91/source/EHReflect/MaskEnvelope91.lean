import EHReflect.MaskSmallAux91
import EHReflect.MaskJTail91

-- Source block MaskSmallEnvelope91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set
open scoped FourierTransform Complex
set_option maxHeartbeats 1000000

def Econst : ℝ := (11/4)^5
def D0 (t : ℝ) := Real.sqrt Econst * Real.sqrt (W t)
def D1 (t : ℝ) := D0 t * (3+2*|2*Real.pi*t|)
theorem Econst_pos : 0<Econst := by norm_num [Econst]
theorem D0_nn (t : ℝ) : 0≤D0 t := by unfold D0;positivity
theorem D1_nn (t : ℝ) : 0≤D1 t := mul_nonneg (D0_nn t) (by positivity)
theorem D0_sq (t : ℝ) : (D0 t)^2=Econst*W t := by
  rw [D0,mul_pow,Real.sq_sqrt Econst_pos.le,Real.sq_sqrt (W_pos t).le]
theorem expJ_le (t : ℝ) : Real.exp (J (|2*Real.pi*t|))≤Econst*W t := by
  refine (Real.exp_le_exp.mpr (J_bound (abs_nonneg (2*Real.pi*t)))).trans ?_
  rw [Real.exp_add,show (3:ℝ)*Real.log (1+|2*Real.pi*t| ^2)=Real.log ((1+|2*Real.pi*t| ^2)^3) from by rw [Real.log_pow];ring,
    Real.exp_log (by positivity),sq_abs,W]
  have he : Real.exp 5≤Econst := by
    rw [show (5:ℝ)=((5:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) (by linarith [Real.exp_one_lt_d9]) 5
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)
theorem rankJ_le (t : ℝ) : 1+J (|2*Real.pi*t|)≤(3+2*|2*Real.pi*t|)^2 := by
  have h := J_bound (abs_nonneg (2*Real.pi*t))
  have hl := Real.log_le_sub_one_of_pos (show 0<1+|2*Real.pi*t| ^2 by positivity)
  have ha := abs_nonneg (2*Real.pi*t)
  nlinarith only [h,hl,ha,sq_nonneg |2*Real.pi*t|]
theorem D0_div (t : ℝ) : D0 t/W t=Real.sqrt Econst*kappa (2*Real.pi*t) := by
  have h : 0<1+(2*Real.pi*t)^2 := by positivity
  have hw : Real.sqrt (W t)=(1+(2*Real.pi*t)^2)*Real.sqrt (1+(2*Real.pi*t)^2) := by
    rw [W,pow_succ,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_of_pos h]
  have hkey : W t=((1+(2*Real.pi*t)^2)*Real.sqrt (1+(2*Real.pi*t)^2))^2 := by
    calc
      W t=(1+(2*Real.pi*t)^2)^2*(1+(2*Real.pi*t)^2) := by unfold W;ring
      _=(1+(2*Real.pi*t)^2)^2*(Real.sqrt (1+(2*Real.pi*t)^2))^2 := by rw [Real.sq_sqrt h.le]
      _=_ := (mul_pow _ _ _).symm
  rw [D0,hw,hkey,kappa]
  field_simp [(Real.sqrt_pos.2 h).ne']
  ring

theorem D1_div (t : ℝ) : D1 t/W t=Real.sqrt Econst*(3*kappa (2*Real.pi*t)+2*(|2*Real.pi*t| *kappa (2*Real.pi*t))) := by
  rw [D1,mul_div_right_comm,D0_div]
  ring
theorem D0_int : Integrable (fun t=>D0 t/W t) := by
  simp_rw [D0_div]
  exact angular_int.const_mul _
theorem D1_int : Integrable (fun t=>D1 t/W t) := by
  simp_rw [D1_div]
  exact ((angular_int.const_mul _).add (angular_abs_int.const_mul _)).const_mul _
theorem D0_bound : (∫ t,D0 t/W t)≤Real.sqrt Econst/3 := by
  simp_rw [D0_div]
  rw [integral_const_mul,angular_total]
  have h := Real.pi_gt_three
  have h' : 1/Real.pi≤1/3 := one_div_le_one_div_of_le (by norm_num) h.le
  exact (mul_le_mul_of_nonneg_left h' (Real.sqrt_nonneg _)).trans_eq (by ring)
theorem D1_bound : (∫ t,D1 t/W t)≤5*Real.sqrt Econst/3 := by
  simp_rw [D1_div]
  rw [integral_const_mul,integral_add (angular_int.const_mul _) (angular_abs_int.const_mul _),
    integral_const_mul,integral_const_mul,angular_total,angular_abs_total]
  have h' : 1/Real.pi≤1/3 := one_div_le_one_div_of_le (by norm_num) Real.pi_gt_three.le
  have hh := mul_le_mul_of_nonneg_left h' (show 0≤5*Real.sqrt Econst by positivity)
  linarith only [hh]
#print axioms expJ_le
#print axioms D0_bound
#print axioms D1_bound
end EHReflect.MaskFourier91

