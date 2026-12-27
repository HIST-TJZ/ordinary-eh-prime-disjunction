import EHReflect.YoungActual
import EHReflect.YoungContract

/-! A sufficient exponent from a product-preserving square completion. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Lattice

open StandardProblem Separate

theorem account : Account 26 24 232 133 3299 6797 108 129 10 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 26 24 232 108 129 81 760 10 68 2 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem funding : Alternate.Budget 26 81 82 251 600 :=
  ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem quadratic_result : FixedResult quadraticLevel :=
  Quadratic.sufficient account selection Alternate.choicePlan funding (e:=8514) (by decide)

theorem quadratic_theta (he : ThetaAt quadraticLevel) : CentralPair ∧ GapOrSums :=
  quadratic_result.2.2 _ le_rfl quadratic_result.2.1 (Or.inl he)

theorem quadratic_psi (he : PsiAt quadraticLevel) : CentralPair ∧ GapOrSums :=
  quadratic_result.2.2 _ le_rfl quadratic_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms funding
#print axioms quadratic_result
#print axioms quadratic_theta
#print axioms quadratic_psi

end EHReflect.Resolution.Quadratic
