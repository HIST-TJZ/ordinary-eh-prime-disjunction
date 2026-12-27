import EHReflect.CutsActual
import EHReflect.CutsContract

/-! A sufficient exponent from the adjacent-cut estimate at the shrinking endpoint. -/
noncomputable section
namespace EHReflect.Resolution.Adjacent
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem selection : Good 34227 314143 19 105000 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem adjacent_result : FixedResult adjacentLevel :=
  sufficient selection Fifth.face (e:=1182720002) (by decide)

theorem adjacent_theta (he : ThetaAt adjacentLevel) : CentralPair ∧ GapOrSums :=
  adjacent_result.2.2 _ le_rfl adjacent_result.2.1 (Or.inl he)

theorem adjacent_psi (he : PsiAt adjacentLevel) : CentralPair ∧ GapOrSums :=
  adjacent_result.2.2 _ le_rfl adjacent_result.2.1 (Or.inr he)

#print axioms selection
#print axioms adjacent_result
#print axioms adjacent_theta
#print axioms adjacent_psi

end EHReflect.Resolution.Adjacent
