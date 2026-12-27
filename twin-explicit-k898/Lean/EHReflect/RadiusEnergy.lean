import EHReflect.RadiusChange
import EHReflect.RadiusMarkSum

/-! Small steps use the slope of the derivative, large steps the slope alone. The bound is independent of the grid size and of the rank cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

variable {d K i : ℕ} {F : ℕ → ℝ}

theorem short_charge (hf : Bounds d F) (hi : i < d) (r : ℕ) :
    charge r d F i ≤ (2:ℝ)^34/d := by
  by_cases hz : i = 0
  · simp only [charge,hz,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,div_zero,zero_mul,mul_zero]
    positivity
  refine (charge_le (B:=(2:ℝ)^17*(i/d)) hi (fun j hj => by
    rw [change_step];exact hf.bend _ _ hj) r).trans_eq ?_
  have hd := Nat.zero_lt_of_lt hi
  field_simp
  ring

theorem long_charge (hf : Bounds d F) (hk : 0 < K) (he : K*512=d) (r : ℕ) :
    (∑ i ∈ Ico K d, charge r d F i) ≤ (2:ℝ)^26 := by
  have h (i : ℕ) (hi : i ∈ Ico K d) :=
    charge_le (B:=(2:ℝ)^8) (mem_Ico.mp hi).2 (F:=F) (fun j hj => by
      rw [change_step];exact slope_cost hf hj) r
  refine (sum_le_sum h).trans ?_
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (inverse_telescope hk (show K ≤ d by omega))
    (by positivity : 0 ≤ (d:ℝ)*((2:ℝ)^8)^2)).trans_eq ?_
  rw [← he,Nat.cast_mul]
  field_simp
  norm_num
  ring

theorem edge_charge (hf : Bounds d F) (hd : 0 < d) (r : ℕ) :
    charge r d F d ≤ (2:ℝ)^14 := by
  have ht (j : ℕ) (hj : j ∈ range d) : |(d:ℝ)*step F 1 j| ≤ 128 := by
    rw [step,show F j-F (j+1) = -(F (j+1)-F j) by ring,mul_neg,abs_neg]
    exact hf.lip _ (mem_range.mp hj)
  have hw := (abs_sum_le_sum_abs _ _).trans (sum_le_sum ht)
  rw [← mul_sum,telescope,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
    sum_const,card_range,nsmul_eq_mul] at hw
  have hs := pow_le_pow_left₀ (abs_nonneg _)
    (le_of_mul_le_mul_left hw (by positivity : (0:ℝ) < d)) 2
  rw [sq_abs] at hs
  rw [charge,Nat.sub_self,← mul_assoc,show (d:ℝ)^2 * (1/(d:ℝ)^2)=1 by field_simp,
    one_mul]
  refine (total_zero r _).trans ?_
  rw [step,zero_add]
  exact hs.trans_eq (by norm_num)

theorem energy (hf : Bounds d F) (hk : 0 < K) (he : K*512=d) (r : ℕ) :
    (d:ℝ)^2 * markedTotal r d F ≤ (2:ℝ)^27 := by
  cases r with
  | zero => simp [markedTotal]
  | succ r =>
    have hd : 0 < d := by omega
    have hs : (∑ i ∈ range K, charge r d F i) ≤ (2:ℝ)^25 := by
      refine (sum_le_sum (fun i hi => short_charge hf
        (lt_of_lt_of_le (mem_range.mp hi) (by omega : K ≤ d)) r)).trans_eq ?_
      rw [sum_const,card_range,nsmul_eq_mul,← he,Nat.cast_mul]
      field_simp
      norm_num
      ring
    rw [sum_charge,sum_range_succ,← sum_range_add_sum_Ico _ (by omega : K ≤ d)]
    exact (add_le_add (add_le_add hs (long_charge hf hk he r)) (edge_charge hf hd r)).trans
      (by norm_num)

#print axioms short_charge
#print axioms long_charge
#print axioms edge_charge
#print axioms energy

end EHReflect.Resolution.Radius
