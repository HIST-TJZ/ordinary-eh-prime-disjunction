import EHReflect.RadiusMark

/-! One further reciprocal coordinate is exactly a second factor of the reciprocal step. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

def markedTotal (r D : ℕ) (F : ℕ → ℝ) := ∑ n ∈ range r, markedMass n D F

def charge (r D : ℕ) (F : ℕ → ℝ) (i : ℕ) :=
  (D:ℝ)^2 * ((1/(i:ℝ)^2) * total r (D-i) (step F i))

theorem sum_charge (r D : ℕ) (F : ℕ → ℝ) :
    (D:ℝ)^2 * markedTotal (r+1) D F = ∑ i ∈ range (D+1), charge r D F i := by
  have h : markedMass 0 D F = 0 := by
    by_cases h : D = 0 <;> simp [markedMass,counts,h,reciprocal]
  rw [markedTotal,sum_range_succ',h,add_zero]
  simp_rw [mark_step]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [charge,total,← mul_sum]

theorem charge_le {i d : ℕ} {F : ℕ → ℝ} {B : ℝ} (hi : i < d)
    (h : ∀ j, j+i < d → |d * step (step F i) 1 j| ≤ B) (r : ℕ) :
    charge r d F i ≤ (1/(i:ℝ)^2)*((d:ℝ)*B^2) := by
  have he := total_bound (Nat.sub_pos_of_lt hi) r (step F i)
  rw [charge,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_)
    (by positivity)
  rw [sqEnergy,mul_sum]
  have hj (j : ℕ) (hj : j ∈ range (d-i)) :
      (d:ℝ)^2 * (step (step F i) 1 j)^2 ≤ B^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h j (by rw [mem_range] at hj;omega)) 2
  refine (sum_le_sum hj).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (sq_nonneg _)

theorem inverse_telescope {K d : ℕ} (hp : 0 < K) (hk : K ≤ d) :
    (∑ i ∈ Ico K d, 1/(i:ℝ)^2) ≤ (2:ℝ)/K := by
  have h (i : ℕ) (hi : i ∈ Ico K d) :
      1/(i:ℝ)^2 ≤ -(2/(↑(i+1):ℝ)) - -(2/(i:ℝ)) := by
    have hu : 1 ≤ (i:ℝ) := by exact_mod_cast hp.trans_le (mem_Ico.mp hi).1
    have hx : 0 < (i:ℝ) := by linarith
    rw [Nat.cast_succ]
    rw [show -(2/((i:ℝ)+1)) - -(2/(i:ℝ)) = 2/(i*((i:ℝ)+1)) by field_simp;ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  refine (sum_le_sum h).trans ?_
  rw [sum_Ico_sub (fun i : ℕ => -(2/(i:ℝ))) hk,sub_neg_eq_add]
  exact add_le_of_nonpos_left (by exact neg_nonpos.mpr (by positivity))

#print axioms sum_charge
#print axioms charge_le
#print axioms inverse_telescope

end EHReflect.Resolution.Radius
