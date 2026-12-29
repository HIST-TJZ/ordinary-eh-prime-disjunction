import EHReflect.WeightActual
import EHReflect.WeightContract

/-! A sufficient exponent from the two separately charged squares and the weighted rank integral. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem selection : Parameters 2912 22064 352344 537143 893756 4741 14264 4703 42358 16 13 := by
  refine ⟨?_,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem weighted_result : FixedResult weightedLevel :=
  sufficient selection Sharp.face (e:=1412098) (by decide)

theorem weighted_theta (he : ThetaAt weightedLevel) : CentralPair ∧ GapOrSums :=
  weighted_result.2.2 _ le_rfl weighted_result.2.1 (Or.inl he)

theorem weighted_psi (he : PsiAt weightedLevel) : CentralPair ∧ GapOrSums :=
  weighted_result.2.2 _ le_rfl weighted_result.2.1 (Or.inr he)

#print axioms selection
#print axioms weighted_result
#print axioms weighted_theta
#print axioms weighted_psi

end EHReflect.Resolution.Weighted
