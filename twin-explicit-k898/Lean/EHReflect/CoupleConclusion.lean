import EHReflect.CoupleActual
import EHReflect.CoupleContract

/-! A sufficient exponent using the prescribed-cut estimate and the reflected interval recurrence. -/
noncomputable section
namespace EHReflect.Resolution.Coupling
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Account 320 296 2840 2558 40874 61287 102365 1749 5288 14 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Shape 320 296 2840 1749 5288 1715 15466 14 11 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem coupling_result : FixedResult couplingLevel :=
  Coupling.sufficient account selection Beta.face (e:=163714) (by decide)

theorem coupling_theta (he : ThetaAt couplingLevel) : CentralPair ∧ GapOrSums :=
  coupling_result.2.2 _ le_rfl coupling_result.2.1 (Or.inl he)

theorem coupling_psi (he : PsiAt couplingLevel) : CentralPair ∧ GapOrSums :=
  coupling_result.2.2 _ le_rfl coupling_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms coupling_result
#print axioms coupling_theta
#print axioms coupling_psi

end EHReflect.Resolution.Coupling
