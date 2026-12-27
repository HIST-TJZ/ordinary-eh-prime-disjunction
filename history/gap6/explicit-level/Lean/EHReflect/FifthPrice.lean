import EHReflect.FifthTail

/-! A fixed numerical cost for the sole remaining increment. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open SizedLimit

theorem expHigh {a : ℝ} (ha : a ≤ 2) : Real.exp (a*Real.log 2) ≤ 4 := by
  have h := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha h)).trans ?_
  rw [two_mul,Real.exp_add,Real.exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

theorem gainEq : gainPrice = 77935415107680 := by
  norm_num [gainPrice,transitionPrice,productPrice,inversePrice,atomPrice,Nat.factorial]

def concrete : Cost (200*allowance) gainPrice (2^134) := by
  refine ⟨368455164182263101993275896941772800000,
    13767992826695884179097192676368953548367244296192000000,
    239069803195275788943360000,by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · rw [firstK,gainEq,allowance]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (expHigh (by norm_num : (2:ℝ)*(81/128) ≤ 2))
        (by positivity)) (by positivity)).trans (by norm_num)
  · norm_num [Four.secondK,gainEq,allowance]
  · rw [massK,allowance]
    exact (mul_le_mul_of_nonneg_left (expHigh (by norm_num : (162:ℝ)/128 ≤ 2))
      (by positivity)).trans (by norm_num)
  · norm_num

theorem rateBound : (1-rho^4)⁻¹ ≤ 64 := by
  have h := pow_pos rho_pos 4
  have hb := one_add_mul_le_pow (show -2 ≤ rho^4-1 by linarith only [h]) 32
  rw [add_sub_cancel,← pow_mul,show 4*32=128 by decide,rho_unit] at hb
  rw [inv_le_iff_one_le_mul₀ (sub_pos.mpr rate)]
  norm_num at hb
  linarith only [hb]

theorem payment {D : ℕ} : due (2^D) (32*(D+17)) ≤ 1/8 := by
  have hu : Up 2 (1-Four.rho)⁻¹ 8 :=
    up2 _ 8 (inv_nonneg.mpr (sub_pos.mpr Four.rho_lt).le) (rho_const.trans (by norm_num))
  have hv : Up 2 (1-Four.rho^4)⁻¹ 6 :=
    up2 _ 6 (inv_nonneg.mpr (sub_pos.mpr rate).le) (rateBound.trans (by norm_num))
  rw [due,← pow_mul,← Nat.mul_assoc,show 4*32=128 by decide,← Four.dy_rho]
  exact ((((up2Pow D).mul hu).mul (upDy (D+17))).mul hv).eighth (by omega)

#print axioms concrete
#print axioms rateBound
#print axioms payment

end EHReflect.Resolution.Fifth
