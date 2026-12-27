import EHReflect.SeparateActual
import EHReflect.SeparateContract

/-! A sufficient exponent from the separate switching and smoothing exponents. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem account : Ledger 1890 1603 20405 13886 221486 340877 566632 4741 14264 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem selection : Shape 1890 1603 20405 4741 14264 4703 42358 16 13 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem separate_result : FixedResult separateLevel :=
  sufficient account selection Sharp.face (e:=888706) (by decide)

theorem separate_theta (he : ThetaAt separateLevel) : CentralPair ∧ GapOrSums :=
  separate_result.2.2 _ le_rfl separate_result.2.1 (Or.inl he)

theorem separate_psi (he : PsiAt separateLevel) : CentralPair ∧ GapOrSums :=
  separate_result.2.2 _ le_rfl separate_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms separate_result
#print axioms separate_theta
#print axioms separate_psi

end EHReflect.Resolution.Separate
