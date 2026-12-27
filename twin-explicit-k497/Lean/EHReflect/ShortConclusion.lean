import EHReflect.ShortActual
import EHReflect.ShortContract

/-! A sufficient exponent from the shorter translation interval. -/
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Lattice

open StandardProblem Separate

theorem account : Account 16 15 137 83 2062 4259 108 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 16 15 137 108 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 83 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem shortShift_result : FixedResult shortShiftLevel :=
  ShortShift.sufficient account selection Alternate.choicePlan funding (e:=5314) (by decide)

theorem shortShift_theta (he : ThetaAt shortShiftLevel) : CentralPair ∧ GapOrSums :=
  shortShift_result.2.2 _ le_rfl shortShift_result.2.1 (Or.inl he)

theorem shortShift_psi (he : PsiAt shortShiftLevel) : CentralPair ∧ GapOrSums :=
  shortShift_result.2.2 _ le_rfl shortShift_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms shortShift_result
#print axioms shortShift_theta
#print axioms shortShift_psi

end EHReflect.Resolution.ShortShift
