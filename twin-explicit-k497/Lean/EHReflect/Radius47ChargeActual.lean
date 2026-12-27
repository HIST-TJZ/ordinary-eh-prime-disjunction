import EHReflect.GridEnergy
import EHReflect.Radius47FdActual

/-! Exact actual count-energy charging before the later marked-rank module is available. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid

def rawCharge (r D : ℕ) (F : ℕ → ℝ) (i : ℕ) :=
  (D:ℝ)^2 * ((1/(i:ℝ)^2) * total r (D-i) (step F i))

theorem raw_charge_pair {D i : ℕ} {F : ℕ → ℝ} (hi : i < D) (r : ℕ) :
    rawCharge r D F i ≤ (1/(i:ℝ)^2) *
      ∑ j ∈ range (D-i), ((D:ℝ)*step (step F i) 1 j)^2 := by
  have he := total_bound (Nat.sub_pos_of_lt hi) r (step F i)
  rw [rawCharge,mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_)
    (by positivity)
  rw [sqEnergy,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem average_edge (D : ℕ) (F : ℕ → ℝ) :
    step (reflectAverage D F) D 0 = 0 := by
  simp [step,reflectAverage]
  ring

theorem raw_charge_average_edge {D : ℕ} (hd : 0 < D) (F : ℕ → ℝ) (r : ℕ) :
    rawCharge r D (reflectAverage D F) D ≤ 0 := by
  rw [rawCharge,Nat.sub_self]
  have h := total_zero r (step (reflectAverage D F) D)
  rw [average_edge,zero_pow (by decide : 2 ≠ 0)] at h
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/(D:ℝ)^2))
    (by positivity)).trans_eq (by ring)

#print axioms raw_charge_pair
#print axioms raw_charge_average_edge
end EHReflect.Resolution.Radius
