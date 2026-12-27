import Mathlib.Data.Complex.ExponentialBounds
import Mathlib.Tactic

noncomputable section
namespace EHReflect.Resolution.Radius

theorem exp2_lt8 : Real.exp 2 ≤ 8 := by
  rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  have h := Real.exp_one_lt_d9
  nlinarith [Real.exp_pos 1]

theorem exp3_lt21 : Real.exp 3 ≤ 21 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 68/25 from Real.exp_one_lt_d9.le.trans (by norm_num)) 3
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  exact h.trans (by norm_num)

theorem exp5_lt169 : Real.exp 5 ≤ 169 := by
  have h := pow_le_pow_left₀ (Real.exp_pos 1).le
    (show Real.exp 1 ≤ 68/25 from Real.exp_one_lt_d9.le.trans (by norm_num)) 5
  rw [← Real.exp_nat_mul] at h
  norm_num at h ⊢
  exact h.trans (by norm_num)

theorem exp_half15 : Real.exp (3/2) ≤ 5 := by
  have h : (Real.exp (3/2))^2 = Real.exp 3 := by rw [← Real.exp_nat_mul];norm_num
  nlinarith only [h,exp3_lt21,Real.exp_pos (3/2)]

theorem exp_half25 : Real.exp (5/2) ≤ 13 := by
  have h : (Real.exp (5/2))^2 = Real.exp 5 := by rw [← Real.exp_nat_mul];norm_num
  nlinarith only [h,exp5_lt169,Real.exp_pos (5/2)]

theorem exp_third5 : Real.exp (5/3) ≤ 6 := by
  have h : (Real.exp (5/3))^3 = Real.exp 5 := by rw [← Real.exp_nat_mul];norm_num
  have h' : Real.exp 5 ≤ (6:ℝ)^3 := exp5_lt169.trans (by norm_num)
  rw [← h] at h'
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num)).mp h'

theorem exp8third : (32:ℝ)/3 < Real.exp (8/3) := by
  have h : Real.exp 1 > 27/10 := (by norm_num : (27:ℝ)/10 < 2.7182818283).trans Real.exp_one_gt_d9
  have h' := (pow_lt_pow_iff_left₀ (show (0:ℝ) ≤ 27/10 by norm_num) (Real.exp_pos 1).le (by decide : 8 ≠ 0)).mpr h
  rw [← Real.exp_nat_mul] at h'
  norm_num at h'
  have he : (Real.exp (8/3))^3 = Real.exp 8 := by rw [← Real.exp_nat_mul];norm_num
  rw [← he] at h'
  have h'' : ((32:ℝ)/3)^3 < (Real.exp (8/3))^3 := by
    refine lt_trans ?_ h'
    norm_num
  exact (pow_lt_pow_iff_left₀ (by norm_num) (Real.exp_pos _).le (by decide)).mp h''

#print axioms exp2_lt8
#print axioms exp3_lt21
#print axioms exp_half15
#print axioms exp_half25
#print axioms exp_third5
#print axioms exp8third
end EHReflect.Resolution.Radius
