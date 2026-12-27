import EHReflect.SizedActual
import EHReflect.SizedContract

/-! A sufficient exponent from uniform asymptotic bounds on both squares. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem face : Plan 29570 29568 88900 207379 :=
  ⟨by decide,singletonCharge (a:=231) (by decide) (by decide),
    tailPaid (by decide) (by decide),by decide⟩

theorem selection : Speed.Params 207379 1872511 21 2497834 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem uniform_result : FixedResult uniformLevel :=
  sufficient selection face (e:=2^35) (by decide)

theorem uniform_theta (he : ThetaAt uniformLevel) : CentralPair ∧ GapOrSums :=
  uniform_result.2.2 _ le_rfl uniform_result.2.1 (Or.inl he)

theorem uniform_psi (he : PsiAt uniformLevel) : CentralPair ∧ GapOrSums :=
  uniform_result.2.2 _ le_rfl uniform_result.2.1 (Or.inr he)

#print axioms face
#print axioms selection
#print axioms uniform_result
#print axioms uniform_theta
#print axioms uniform_psi

end EHReflect.Resolution.SizedLimit
