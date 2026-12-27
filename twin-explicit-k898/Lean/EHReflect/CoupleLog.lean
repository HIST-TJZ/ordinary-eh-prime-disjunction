import EHReflect.CoupleSplit

/-! A logarithmic potential pays for the extra common slots created before the prescribed cut is hit. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def price (A B r : ℝ) (p : ℕ) : ℝ := 3*(A+B*(r+1+4*Real.log p))

variable {A B : ℝ}

theorem price_step (hB : 0 ≤ B) (A r : ℝ) {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    price A B (r+1) q ≤ price A B r p + 3*B - (12*B/p)*((p:ℝ)-q) := by
  have h₁ : 0 < (p:ℝ) := by positivity
  have h₂ : 0 < (q:ℝ) := by positivity
  have h := Real.log_le_sub_one_of_pos (div_pos h₂ h₁)
  rw [Real.log_div h₂.ne' h₁.ne'] at h
  have h₃ := mul_le_mul_of_nonneg_left h hB
  have he : 12*B/p*((p:ℝ)-q) = 12*B - 12*(B*((q:ℝ)/p)) := by
    field_simp
    ring
  rw [he,price,price]
  linarith only [h₃]

theorem price_floor (hB : 0 ≤ B) (A r : ℝ) {p : ℕ} (hp : 0 < p) :
    3*(A+B*(r+1)) ≤ price A B r p := by
  have h := Real.log_nonneg (show 1 ≤ (p:ℝ) by exact_mod_cast hp)
  unfold price
  linarith only [mul_nonneg hB h]

theorem sum_up (a : ℕ) : (∑ i ∈ range a, ((i:ℝ)+1)) = (a:ℝ)*(a+1)/2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

theorem sum_down (a : ℕ) : (∑ i ∈ range a, ((a:ℝ)-i)) = (a:ℝ)*(a+1)/2 := by
  have h := sum_up a
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [h]

theorem sum_gap (hB : 0 ≤ B) (a b : ℕ) :
    3*B*((a:ℝ)+b) ≤ 12*B/((a:ℝ)+b+1) *
      ((a:ℝ)*(a+1)/2+(b:ℝ)*(b+1)/2) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).2
  have h₁ := mul_nonneg hB (sq_nonneg ((a:ℝ)-b))
  have h₂ : 0 ≤ B*((a:ℝ)+b) := by positivity
  linarith only [h₁,h₂]

#print axioms price_step
#print axioms price_floor
#print axioms sum_up
#print axioms sum_down
#print axioms sum_gap
end EHReflect.Moments.Coupled
