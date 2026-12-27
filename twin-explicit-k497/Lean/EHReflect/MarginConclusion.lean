import EHReflect.MarginActual
import EHReflect.MarginContract

/-! An explicit sufficient level using the local endpoint estimates. -/
noncomputable section
namespace EHReflect.Resolution.Margin
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Occupied (Mesh)

open StandardProblem Separate

theorem account : Account 13 12 116 43 1699 1894 69 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 13 12 116 69 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 43 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem margin_result : FixedResult marginLevel :=
  Margin.sufficient account selection Alternate.choicePlan funding (e:=2754) (by decide)

theorem margin_theta (he : ThetaAt marginLevel) : CentralPair ∧ GapOrSums :=
  margin_result.2.2 _ le_rfl margin_result.2.1 (Or.inl he)

theorem margin_psi (he : PsiAt marginLevel) : CentralPair ∧ GapOrSums :=
  margin_result.2.2 _ le_rfl margin_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms margin_result
#print axioms margin_theta
#print axioms margin_psi

end EHReflect.Resolution.Margin
