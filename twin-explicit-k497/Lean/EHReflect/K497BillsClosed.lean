import EHReflect.K497Closed
import EHReflect.K497K2RunAggregateB
import EHReflect.K497K2RunAggregateR
noncomputable section
namespace EHReflect.Resolution.K497Integration
open K497 Radius StandardProblem
theorem broadBill : (k2Bill false:ℝ)/k2den≤385/100 := by
  rw [billTotalB]
  norm_num [k2den,k2S,k2W]
theorem reflectBill : (k2Bill true:ℝ)/k2den≤119/10 := by
  rw [billTotalR]
  norm_num [k2den,k2S,k2W]
theorem K497_closed : FixedResult (1-1/((2^497:ℕ):ℝ)) :=
  K497_closed_from_bills broadBill reflectBill
#print axioms broadBill
#print axioms reflectBill
#print axioms K497_closed
end EHReflect.Resolution.K497Integration
