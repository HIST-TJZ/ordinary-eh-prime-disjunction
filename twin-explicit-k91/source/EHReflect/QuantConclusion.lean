import EHReflect.QuantLevel
import EHReflect.QuantCosts
import EHReflect.QuantGain
import EHReflect.QuantFourth

/-! A fully specified ordinary EH level. Its index is obtained by finite
arithmetic with natural powers, factorials, integer logarithms, and
ceilings of rational quantities. No quantitative prime distribution
estimate enters the selection of the exponent. -/
noncomputable section
namespace EHReflect.Resolution
open StandardProblem

open Arithmetic Short Path

/-- Only rational expressions and integer operations. This separate
definition keeps proof fields about arithmetic progressions out of the
index, even in the dependency graph. -/
def numericRates : Rates where
  A := max (sqConst (transitionPrice 5)) (max (4*shieldPrice^2)
    (max (2*envelopeRate (reversePrice 2) shieldPrice)
      (2*envelopeRate (reversePrice 3) shieldPrice)))
  nn := le_trans (by positivity) (le_max_of_le_right (le_max_left _ _))
  thirdCost := fun m => 3*(sqConst (transitionPrice 5) / width m)*(shieldPrice/(1/64)*4)+1
  pairCost := fun j k =>
    pairBudget (approxPrice j) shieldPrice (edge j k) +
      pairBudget (approxPrice k) shieldPrice (edge j k)

theorem numeric_eq : numericRates = explicitCosts.rates := rfl

def kPrice := fourthPrice (approxPrice (secondIndex numericRates gainPrice))
def explicitIndex := formula numericRates gainPrice kPrice
def explicitThreshold := thresholdAt explicitIndex

theorem explicit_refutation (β : Type*) (u : Ultrafilter ℕ) :
    Refutes β u numericRates explicitIndex :=
  formula_refutes numericRates gain_numeric
    (priced_fourth (profile_numeric (secondIndex numericRates gainPrice))) β u

theorem calculated_result : FixedResult explicitThreshold :=
  thresholdAt_result explicitCosts (explicit_refutation Arithmetic.Label anchor)

theorem calculated_theta (he : ThetaAt explicitThreshold) : CentralPair ∧ GapOrSums :=
  calculated_result.2.2 _ le_rfl calculated_result.2.1 (Or.inl he)

theorem calculated_psi (he : PsiAt explicitThreshold) : CentralPair ∧ GapOrSums :=
  calculated_result.2.2 _ le_rfl calculated_result.2.1 (Or.inr he)

theorem calculated_formula :
    explicitThreshold = 1 - 1/((2:ℝ)*explicitIndex+2) :=
  thresholdAt_one explicitIndex

#print axioms numeric_eq
#print axioms explicitThreshold
#print axioms explicit_refutation
#print axioms calculated_result
#print axioms calculated_theta
#print axioms calculated_psi
#print axioms calculated_formula
end EHReflect.Resolution
