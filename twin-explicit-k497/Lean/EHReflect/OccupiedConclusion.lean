import EHReflect.OccupiedActual
import EHReflect.OccupiedContract

/-! An explicit sufficient level using the two count vectors. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Thin (Account)

open StandardProblem Separate

theorem account : Account 15 14 130 48 1941 2122 69 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 15 14 130 69 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 48 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem occupied_result : FixedResult occupiedLevel :=
  Occupied.sufficient account selection Alternate.choicePlan funding (e:=3074) (by decide)

theorem occupied_theta (he : ThetaAt occupiedLevel) : CentralPair ∧ GapOrSums :=
  occupied_result.2.2 _ le_rfl occupied_result.2.1 (Or.inl he)

theorem occupied_psi (he : PsiAt occupiedLevel) : CentralPair ∧ GapOrSums :=
  occupied_result.2.2 _ le_rfl occupied_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms occupied_result
#print axioms occupied_theta
#print axioms occupied_psi

end EHReflect.Resolution.Occupied
