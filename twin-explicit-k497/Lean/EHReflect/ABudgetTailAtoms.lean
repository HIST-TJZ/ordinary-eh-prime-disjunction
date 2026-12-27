import EHReflect.ABudgetModular
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Resolution.ABudget.Interval

theorem expTail25 : Real.exp (-25) ≤ ((3:ℝ)/8)^25 := by
  have h : (8:ℝ)/3 ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hh := inv_anti₀ (by norm_num : (0:ℝ)<8/3) h
  have h1 : Real.exp (-1) ≤ (3:ℝ)/8 := by
    rw [Real.exp_neg]
    convert hh using 1; norm_num
  have hp := pow_le_pow_left₀ (Real.exp_pos (-1)).le h1 25
  rw [← Real.exp_nat_mul] at hp
  norm_num at hp ⊢
  exact hp

theorem powerTail (n : ℕ) (t : ℝ) (ht : 50 ≤ t) :
    t^n * Real.exp (-t) ≤ (2:ℝ)^n*n.factorial*((3:ℝ)/8)^25 := by
  have ht0 : 0 ≤ t := by linarith
  have h := Real.pow_div_factorial_le_exp (t/2) (by positivity) n
  have hn : 0 < (n.factorial:ℝ) := by positivity
  have hh := (div_le_iff₀ hn).mp h
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ (2:ℝ)^n by positivity)
  have h2 : t^n ≤ ((2:ℝ)^n*n.factorial)*Real.exp (t/2) := by
    rw [show t^n = (2:ℝ)^n*(t/2)^n by rw [← mul_pow]; congr 1; ring]
    nlinarith only [h1]
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-t)).le
  have h4 : Real.exp (t/2)*Real.exp (-t) ≤ ((3:ℝ)/8)^25 := by
    rw [← Real.exp_add]
    exact (Real.exp_le_exp.mpr (by linarith only [ht] : t/2 + -t ≤ -25)).trans expTail25
  exact h3.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by positivity))

def tailCoeff : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | 2 => 480
  | 3 => 71424
  | 4 => 19814400
  | 5 => 8830771200
  | _ => 0

theorem atomTail (k : ℕ) (hk : k ≤ 5) (t : ℝ) (ht : 50 ≤ t) :
    |atomForm k t| ≤ tailCoeff k*((3:ℝ)/8)^25 := by
  have h0 := powerTail 0 t ht
  have h2 := powerTail 2 t ht
  have h3 := powerTail 3 t ht
  have h4 := powerTail 4 t ht
  have h5 := powerTail 5 t ht
  have h6 := powerTail 6 t ht
  have h7 := powerTail 7 t ht
  have h8 := powerTail 8 t ht
  have h9 := powerTail 9 t ht
  have h10 := powerTail 10 t ht
  have ht0 : 0 ≤ t := by linarith
  have he := (Real.exp_pos (-t)).le
  have n2 : 0 ≤ t^2*Real.exp (-t) := by positivity
  have n3 : 0 ≤ t^3*Real.exp (-t) := by positivity
  have n4 : 0 ≤ t^4*Real.exp (-t) := by positivity
  have n5 : 0 ≤ t^5*Real.exp (-t) := by positivity
  have n6 : 0 ≤ t^6*Real.exp (-t) := by positivity
  have n7 : 0 ≤ t^7*Real.exp (-t) := by positivity
  have n8 : 0 ≤ t^8*Real.exp (-t) := by positivity
  have n9 : 0 ≤ t^9*Real.exp (-t) := by positivity
  have n10 : 0 ≤ t^10*Real.exp (-t) := by positivity
  norm_num at h0 h2 h3 h4 h5 h6 h7 h8 h9 h10
  interval_cases k <;>
    simp only [atomForm,coeffs,horner,List.foldr_cons,List.foldr_nil, Rat.cast_ofNat, Rat.cast_neg,zero_mul,zero_add,tailCoeff] <;>
    rw [abs_le] <;> constructor <;> norm_num <;>
    linarith only [h0,h2,h3,h4,h5,h6,h7,h8,h9,h10,he,n2,n3,n4,n5,n6,n7,n8,n9,n10]

#print axioms expTail25
#print axioms powerTail
#print axioms atomTail
end EHReflect.Resolution.ABudget.Interval
