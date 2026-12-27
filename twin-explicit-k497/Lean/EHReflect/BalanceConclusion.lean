import EHReflect.BalanceActual
import EHReflect.BalanceContract

/-! A sufficient exponent from the symmetric mixed defect and the adjacent cuts. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem selection : Good 14891 140119 18 22588 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide⟩

theorem balance_result : FixedResult balanceLevel :=
  sufficient selection Marked.face (e:=23130114) (by decide)

theorem balance_theta (he : ThetaAt balanceLevel) : CentralPair ∧ GapOrSums :=
  balance_result.2.2 _ le_rfl balance_result.2.1 (Or.inl he)

theorem balance_psi (he : PsiAt balanceLevel) : CentralPair ∧ GapOrSums :=
  balance_result.2.2 _ le_rfl balance_result.2.1 (Or.inr he)

#print axioms selection
#print axioms balance_result
#print axioms balance_theta
#print axioms balance_psi

end EHReflect.Resolution.Balance
