import EHReflect.QuantThird
import EHReflect.ABudgetForwardBudget
noncomputable section
namespace EHReflect.Resolution.ABudget
open Moments Path
theorem productMass_exact (f : Parts → ℝ) :
    integralMom f (ones 3) = 120 * productMass f 2 := by
  rw [show (3:ℕ)=2+1 by decide,product_moment]
  norm_num [weight,Nat.factorial]
def exactOddCost (A : ℝ) := (4*(6:ℝ)^4/120)*forwardBudget A
theorem exactOddCost_nn {A : ℝ} (hA : 0 ≤ A) : 0 ≤ exactOddCost A :=
  mul_nonneg (by norm_num) (forwardBudget_nn hA)
#print axioms productMass_exact
end EHReflect.Resolution.ABudget
