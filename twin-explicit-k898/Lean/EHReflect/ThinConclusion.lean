import EHReflect.ThinActual
import EHReflect.ThinContract

/-! An explicit sufficient level using the rank-three restriction. -/
noncomputable section
namespace EHReflect.Resolution.Thin
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Lattice

open StandardProblem Separate

theorem account : Account 16 15 137 51 2062 2236 108 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 16 15 137 108 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 51 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem thin_result : FixedResult thinLevel :=
  Thin.sufficient account selection Alternate.choicePlan funding (e:=3266) (by decide)

theorem thin_theta (he : ThetaAt thinLevel) : CentralPair ∧ GapOrSums :=
  thin_result.2.2 _ le_rfl thin_result.2.1 (Or.inl he)

theorem thin_psi (he : PsiAt thinLevel) : CentralPair ∧ GapOrSums :=
  thin_result.2.2 _ le_rfl thin_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms thin_result
#print axioms thin_theta
#print axioms thin_psi

end EHReflect.Resolution.Thin
