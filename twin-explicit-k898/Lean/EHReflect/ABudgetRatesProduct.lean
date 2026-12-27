import EHReflect.ABudgetProductExact
import EHReflect.ABudgetRates
noncomputable section
namespace EHReflect.Resolution.ABudget
open Tower
theorem exactOdd58 : Up 2 (exactOddCost ShortShift.prices.A) 58 := by
  constructor <;> norm_num [exactOddCost,forwardBudget,ShortShift.prices,ShortShift.amount]
#print axioms exactOdd58
end EHReflect.Resolution.ABudget
