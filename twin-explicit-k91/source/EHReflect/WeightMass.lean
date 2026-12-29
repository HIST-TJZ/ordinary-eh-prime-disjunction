import EHReflect.WeightTensor

/-! Pay the full fourth-base rank weight inside the factorial integral. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

theorem fourMass {M : ℕ} (hm : 2 ≤ M) (n : ℕ) :
    (4:ℝ)^n * (∫ t, probe M t ∂simplex n 1) ≤ ((n+1).factorial:ℝ)*(81*(M:ℝ)^4) := by
  let a := ∫ x, geom M x ∂unitMeasure
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₁ := Real.pow_div_factorial_le_exp (4*a) (mul_nonneg (by norm_num) (geomNonneg M)) n
  have h₂ : Real.exp a ≤ 3*(M:ℝ) := by
    apply (Real.exp_le_exp.mpr (logCost hm)).trans
    rw [Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) hp.le
  have he : Real.exp (4*a) ≤ 81*(M:ℝ)^4 := by
    rw [show (4:ℝ)=↑(4:ℕ) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le h₂ 4).trans_eq (by ring)
  have h₃ := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (h₁.trans he)
  apply (mul_le_mul_of_nonneg_left (markedProbe M n) (by positivity : (0:ℝ) ≤ 4^n)).trans
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change (4:ℝ)^n * (((n:ℝ)+1)*a^n) ≤ _
  rw [mul_pow] at h₃
  linarith only [mul_le_mul_of_nonneg_left h₃ (show 0 ≤ (n:ℝ)+1 by positivity)]

def factor (n i : ℕ) := 512 * Four.dy i ^ 2 * (4:ℝ)^n / ((n+1).factorial:ℝ)

theorem factor_pos (n i : ℕ) : 0 < factor n i := by
  have := Four.dy_pos i
  unfold factor
  positivity

theorem massBound {M : ℕ} (hm : 2 ≤ M) (n i : ℕ) :
    factor n i * (∫ t, probe M t ∂simplex n 1) ≤
      512*Four.dy i ^ 2 * (81*(M:ℝ)^4) := by
  rw [factor,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left (fourMass hm n)
    (show 0 ≤ 512*Four.dy i^2 by positivity)]

#print axioms fourMass
#print axioms factor_pos
#print axioms massBound
end EHReflect.Resolution.Weighted
