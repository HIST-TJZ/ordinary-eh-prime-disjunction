import EHReflect.K224FineOdd
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.Moments.K497
open MeasureTheory Filter Set Topology Limit Completion

theorem log26_gt : (3:ℝ) < Real.log 26 := by
  rw [← Real.log_exp 3]
  apply Real.log_lt_log (Real.exp_pos _)
  have h : Real.exp 1 < 11/4 := Real.exp_one_lt_d9.trans (by norm_num)
  have he : Real.exp (3:ℝ)=Real.exp 1^3 := by
    simpa only [Nat.cast_ofNat,mul_one] using (Real.exp_nat_mul (1:ℝ) 3)
  rw [he]
  exact (pow_lt_pow_left₀ h (Real.exp_pos _).le (by decide : 3≠0)).trans (by norm_num : (11/4:ℝ)^3<26)

theorem log_cap26 {s : ℝ} {m : ℕ} (hs : 0<s) (hm : 1≤(2:ℝ)^m*s) :
    Real.log (1/(26*s)) ≤ (7/10:ℝ)*m-3 := by
  have hd : 1/s≤(2:ℝ)^m := (div_le_iff₀ hs).2 hm
  have he := Real.log_le_log (div_pos zero_lt_one hs) hd
  rw [Real.log_pow] at he
  have hlog : Real.log 2 ≤ 7/10 := Real.log_two_lt_d9.le.trans (by norm_num)
  rw [Real.log_div one_ne_zero (mul_pos (by norm_num) hs).ne',Real.log_mul (by norm_num : (26:ℝ)≠0) hs.ne',Real.log_one]
  rw [Real.log_div one_ne_zero hs.ne',Real.log_one] at he
  linarith only [he,mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg m),log26_gt]

def fineOddCap (A b : ℝ) (m : ℕ) : ℝ :=
  A*b*(20*(9+4*26^3*6*b)+15*(max (156:ℝ) (78+18*(1+7/10*m-3))+4*26^3*6*b))/120

theorem odd_fine26 {a : Parts→ℝ} {M A b : ℝ} {m : ℕ}
    (ha : Completion a M b 0 A) (hz : a [1]=0) (hA : 0≤A) (hb : 0<b)
    (hroom : 26*b<1) (hm : 1≤(2:ℝ)^m*b)
    (hl : Almost (fun t => 26*b<firstVal t →
      |quad M a t|≤3*A ∧ |cubic M a t|≤9*A*b)) :
    productMass a 2 ≤ fineOddCap A b m := by
  have hAb : 0≤A*b := mul_nonneg hA hb.le
  have hCD : 2*(9*A*b) ≤ (3*A)*(26*b) := by nlinarith only [hAb]
  have hu := odd_local_split ha hz hA hb (show 0<26*b by positivity) hroom
    (show 0≤3*A by positivity) (show 0≤9*A*b by positivity) hCD hl
  have hhlog := log_cap26 hb hm
  have hwm : 0≤18*(A*b) := by positivity
  have hlogmul := mul_le_mul_of_nonneg_left hhlog hwm
  have h1 : 2*(3*A)*(26*b) = A*b*156 := by ring
  have h2 : (3*A)*(26*b)+2*(9*A*b)+2*(9*A*b)*Real.log (1/(26*b)) ≤
      A*b*(78+18*(1+7/10*m-3)) := by nlinarith only [hlogmul]
  have hmax : max (2*(3*A)*(26*b)) ((3*A)*(26*b)+2*(9*A*b)+2*(9*A*b)*Real.log (1/(26*b))) ≤
      A*b*max (156:ℝ) (78+18*(1+7/10*m-3)) := by
    apply max_le
    · rw [h1]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) hAb
    · exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hAb)
  have hbb : 4*(A/b)*(26*b)^2*6*(26*b)=A*b*(4*26^3*6*b) := by
    field_simp [hb.ne'];ring
  apply hu.trans
  rw [hbb]
  unfold fineOddCap
  linarith only [hmax]
#print axioms odd_fine26
end EHReflect.Moments.K497
