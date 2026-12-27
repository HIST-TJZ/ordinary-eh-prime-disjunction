import EHReflect.RadiusActual
import EHReflect.RadiusContract

/-! An explicit sufficient level using the reciprocal minimum weights. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Margin.Account 11 11 77 38 1453 1658 82 71 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 11 11 77 82 71 81 760 10 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 38 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem radius_result : FixedResult radiusLevel :=
  Radius.sufficient account selection Alternate.choicePlan funding left_bend right_bend
    (e:=2434) (by decide)

theorem radius_theta (he : ThetaAt radiusLevel) : CentralPair ∧ GapOrSums :=
  radius_result.2.2 _ le_rfl radius_result.2.1 (Or.inl he)

theorem radius_psi (he : PsiAt radiusLevel) : CentralPair ∧ GapOrSums :=
  radius_result.2.2 _ le_rfl radius_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms radius_result
#print axioms radius_theta
#print axioms radius_psi

end EHReflect.Resolution.Radius
