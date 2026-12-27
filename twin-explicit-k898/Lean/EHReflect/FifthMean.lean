import EHReflect.SizedConclusion

/-! A fifth-power interpolation specialized to the opposite singleton. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

theorem mean {a b c t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ht : t^5 ≤ a*b^2*c^2) : 5*t ≤ a+2*b+2*c := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (by norm_num : (0:ℝ) ≤ 1/5) (by norm_num : (0:ℝ) ≤ 2/5)
    (by norm_num : (0:ℝ) ≤ 2/5) ha hb hc (by norm_num)
  have h' : t ≤ a^((1:ℝ)/5) * b^((2:ℝ)/5) * c^((2:ℝ)/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ (0:ℕ)) (by positivity)
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast ha,← Real.rpow_mul_natCast hb,
      ← Real.rpow_mul_natCast hc]
    rw [show (1:ℝ)/5 * ↑(5:ℕ) = 1 by norm_num,
      show (2:ℝ)/5 * ↑(5:ℕ) = ↑(2:ℕ) by norm_num,
      Real.rpow_one,Real.rpow_natCast,Real.rpow_natCast]
    exact ht
  linarith only [h'.trans h]

def firstTest (r : ℕ) (x : ℝ) := (81/128:ℝ)^r * |x| / denom r
def massTest (r : ℕ) := (162/128:ℝ)^r / denom r

theorem tilt : ((401:ℝ)/400)^5 < (81/128)*(162/128)^2 := by norm_num

theorem rank (r : ℕ) : (denom r/2) ^ 5 ≤ ((81/128:ℝ)*(162/128)^2)^r := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/400) r
  have h₁ : denom r/2 ≤ ((401:ℝ)/400)^r := by
    rw [show (401:ℝ)/400 = 1+1/400 by norm_num]
    exact le_trans (by unfold denom; linarith) h
  calc
    _ ≤ (((401:ℝ)/400)^r)^5 := pow_le_pow_left₀ (div_nonneg (den_pos _).le (by norm_num)) h₁ _
    _ = (((401:ℝ)/400)^5)^r := pow_right_comm _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) tilt.le r

theorem point {x y : ℝ} (hy : |y| ≤ 1/2) (r : ℕ) :
    ‖x*y‖^5 ≤ firstTest r x * (B r x)^2 * (massTest r)^2 := by
  have h := den_pos r
  have he := rank r
  rw [div_pow] at he
  have hn : (1/2:ℝ)^5 ≤ ((81/128:ℝ)*(162/128)^2)^r / (denom r)^5 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl) he
  rw [Real.norm_eq_abs,abs_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hy 5).trans hn)
    (show 0 ≤ |x|^5 by positivity)).trans
  unfold firstTest B massTest
  rw [mul_pow (81/128:ℝ),pow_right_comm (162/128:ℝ) 2 r,
    show |x|^5 = |x| * (|x|^2)^2 by ring,sq_abs]
  exact le_of_eq (by ring)

theorem scaled {a b c D : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a*b^2*c^2 ≤ D^5) (r : ℕ) (x y : ℝ) (hy : |y| ≤ 1/2) :
    5/D * ‖x*y‖ ≤ firstTest r x/a + 2*(B r x/b) + 2*(massTest r/c) := by
  have h := den_pos r
  have h₁ : 0 ≤ firstTest r x := by unfold firstTest; positivity
  have h₂ : 0 ≤ B r x := by unfold B; positivity
  have h₃ : 0 ≤ massTest r := by unfold massTest; positivity
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply mean (by positivity) (by positivity) (by positivity)
  rw [div_pow,div_pow,div_pow,div_mul_div_comm,div_mul_div_comm]
  exact div_le_div₀ (by positivity) (point hy r) (by positivity) hs

#print axioms mean
#print axioms rank
#print axioms point
#print axioms scaled

end EHReflect.Resolution.Fifth
