import EHReflect.Radius47Parity
import EHReflect.Radius47ChargeActual

/-! Keep the actual pair sum instead of replacing it by D times a supremum. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Moments Grid Weighted

def mixedEnergy (D : ℕ) (F : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range D, (1/(i:ℝ)^2) *
    ∑ j ∈ range (D-i), ((D:ℝ)*step (step F i) 1 j)^2

theorem charge_pair {D i : ℕ} {F : ℕ → ℝ} (hi : i < D) (r : ℕ) :
    charge r D F i ≤ (1/(i:ℝ)^2) *
      ∑ j ∈ range (D-i), ((D:ℝ)*step (step F i) 1 j)^2 :=
  raw_charge_pair hi r

theorem charge_average_edge {D : ℕ} (hd : 0 < D) (F : ℕ → ℝ) (r : ℕ) :
    charge r D (reflectAverage D F) D ≤ 0 :=
  raw_charge_average_edge hd F r

theorem marked_average_bound {D : ℕ} (hd : 0 < D) (F : ℕ → ℝ) (r : ℕ) :
    (D:ℝ)^2 * (∑ n ∈ ranks r, markedMass (n+1) D F) ≤
      mixedEnergy D (reflectAverage D F) := by
  have hp := mul_le_mul_of_nonneg_left (even_projection_bound r D F) (sq_nonneg (D:ℝ))
  refine hp.trans ?_
  rw [sum_charge,sum_range_succ]
  have h := sum_le_sum (s:=range D) fun i hi =>
    charge_pair (F:=reflectAverage D F) (mem_range.mp hi) r
  exact (add_le_add h (charge_average_edge hd F r)).trans_eq (by simp [mixedEnergy])

#print axioms charge_pair
#print axioms charge_average_edge
#print axioms marked_average_bound
end EHReflect.Resolution.Radius
