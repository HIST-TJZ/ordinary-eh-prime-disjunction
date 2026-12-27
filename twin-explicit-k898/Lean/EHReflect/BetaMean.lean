import EHReflect.BetaBump

/-! Absorb the rank denominator in two complementary exponential weights. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

def leftTest (r : ℕ) (x : ℝ) := (3/4:ℝ)^r * x^2 / denom r
def massTest (r : ℕ) := (172/128:ℝ)^r / denom r

theorem rank (r : ℕ) : (denom r/2)^2 ≤ ((3/4:ℝ)*(172/128))^r := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/400) r
  have h₁ : denom r/2 ≤ ((401:ℝ)/400)^r := by
    rw [show (401:ℝ)/400 = 1+1/400 by norm_num]
    exact le_trans (by unfold denom; linarith) h
  calc
    _ ≤ (((401:ℝ)/400)^r)^2 := pow_le_pow_left₀ (div_nonneg (den_pos _).le (by norm_num)) h₁ _
    _ = (((401:ℝ)/400)^2)^r := pow_right_comm _ _ _
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (by norm_num) r

theorem point {x y : ℝ} (hy : |y| ≤ 1/2) (r : ℕ) :
    ‖x*y‖^2 ≤ leftTest r x * massTest r := by
  have h := den_pos r
  have he := rank r
  rw [div_pow] at he
  have hn : (1/2:ℝ)^2 ≤ ((3/4:ℝ)*(172/128))^r / (denom r)^2 := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (by ring_nf; exact le_rfl) he
  rw [Real.norm_eq_abs,abs_mul,mul_pow]
  apply (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hy 2).trans hn)
    (show 0 ≤ |x|^2 by positivity)).trans
  unfold leftTest massTest
  rw [mul_pow (3/4:ℝ),sq_abs]
  exact le_of_eq (by ring)

theorem amgm {x a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : x^2 ≤ a*b) :
    2*x ≤ a+b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  linarith only [h,sq_nonneg (a-b)]

theorem scaled {a c D : ℝ} (ha : 0 < a) (hc : 0 < c) (hs : a*c ≤ D^2)
    (r : ℕ) (x y : ℝ) (hy : |y| ≤ 1/2) :
    2/D * ‖x*y‖ ≤ leftTest r x/a + massTest r/c := by
  have h := den_pos r
  have h₁ : 0 ≤ leftTest r x := by unfold leftTest; positivity
  have h₂ : 0 ≤ massTest r := by unfold massTest; positivity
  rw [div_mul_eq_mul_div,mul_div_assoc]
  apply amgm (by positivity) (by positivity)
  rw [div_pow,div_mul_div_comm]
  exact div_le_div₀ (by positivity) (point hy r) (by positivity) hs

#print axioms rank
#print axioms point
#print axioms amgm
#print axioms scaled

end EHReflect.Resolution.Beta
