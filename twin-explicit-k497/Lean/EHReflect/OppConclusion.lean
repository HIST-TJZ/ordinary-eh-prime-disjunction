import EHReflect.OppActual
import EHReflect.OppContract

/-! A sufficient exponent using alternated quotient control on the switched boards. -/
noncomputable section
namespace EHReflect.Resolution.Alternate
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Lattice

open StandardProblem Separate

theorem account : Coupling.Account 26 24 232 209 3299 4896 8399 108 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 26 24 232 108 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Budget 26 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem alternate_result : FixedResult alternateLevel :=
  Alternate.sufficient account selection choicePlan funding (e:=13378) (by decide)

theorem alternate_theta (he : ThetaAt alternateLevel) : CentralPair ∧ GapOrSums :=
  alternate_result.2.2 _ le_rfl alternate_result.2.1 (Or.inl he)

theorem alternate_psi (he : PsiAt alternateLevel) : CentralPair ∧ GapOrSums :=
  alternate_result.2.2 _ le_rfl alternate_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms alternate_result
#print axioms alternate_theta
#print axioms alternate_psi

end EHReflect.Resolution.Alternate
