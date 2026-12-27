import EHReflect.FifthActual
import EHReflect.FifthContract

/-! A sufficient exponent from a single-column estimate at the last step. -/
noncomputable section
namespace EHReflect.Resolution.Fifth
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem face : Plan 4834 4832 14692 34227 :=
  ⟨by decide,payment (D:=134),
    SizedLimit.tailPaid (by decide) (by decide),by decide⟩

theorem selection : Speed.Params 34227 314143 19 419999 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem singleton_result : FixedResult singletonLevel :=
  sufficient selection face (e:=4730868738) (by decide)

theorem singleton_theta (he : ThetaAt singletonLevel) : CentralPair ∧ GapOrSums :=
  singleton_result.2.2 _ le_rfl singleton_result.2.1 (Or.inl he)

theorem singleton_psi (he : PsiAt singletonLevel) : CentralPair ∧ GapOrSums :=
  singleton_result.2.2 _ le_rfl singleton_result.2.1 (Or.inr he)

#print axioms face
#print axioms selection
#print axioms singleton_result
#print axioms singleton_theta
#print axioms singleton_psi

end EHReflect.Resolution.Fifth
