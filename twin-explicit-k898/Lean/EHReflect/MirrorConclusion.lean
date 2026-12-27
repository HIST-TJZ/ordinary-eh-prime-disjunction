import EHReflect.MirrorActual
import EHReflect.MirrorContract

/-! A sufficient exponent from the exact first reflection. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem face : Face 797058 797056 10367794 21532655 :=
  ⟨by decide,⟨6227,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Speed.Params 21532655 193799995 28 258401184 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem mirror_result : FixedResult mirrorLevel :=
  sufficient selection face (e:=2^42) (by decide)

theorem mirror_theta (he : ThetaAt mirrorLevel) : CentralPair ∧ GapOrSums :=
  mirror_result.2.2 _ le_rfl mirror_result.2.1 (Or.inl he)

theorem mirror_psi (he : PsiAt mirrorLevel) : CentralPair ∧ GapOrSums :=
  mirror_result.2.2 _ le_rfl mirror_result.2.1 (Or.inr he)

#print axioms face
#print axioms selection
#print axioms mirror_result
#print axioms mirror_theta
#print axioms mirror_psi

end EHReflect.Resolution.Mirror
