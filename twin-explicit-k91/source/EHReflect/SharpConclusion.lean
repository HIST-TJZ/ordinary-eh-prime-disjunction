import EHReflect.BalanceConclusion
import EHReflect.SharpActual
import EHReflect.SharpContract

/-! A sufficient exponent from the uniform arithmetic square bound and two derivative estimates. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem face : Plan 1538 1536 1578 4703 :=
  ⟨by decide,Fifth.payment (D:=31),Sharp.paid (by decide) (by decide),by decide⟩

theorem selection : Good 4703 42358 16 7166 := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem sharp_result : FixedResult sharpLevel :=
  sufficient selection Sharp.face (e:=7337986) (by decide)

theorem sharp_theta (he : ThetaAt sharpLevel) : CentralPair ∧ GapOrSums :=
  sharp_result.2.2 _ le_rfl sharp_result.2.1 (Or.inl he)

theorem sharp_psi (he : PsiAt sharpLevel) : CentralPair ∧ GapOrSums :=
  sharp_result.2.2 _ le_rfl sharp_result.2.1 (Or.inr he)

#print axioms face
#print axioms selection
#print axioms sharp_result
#print axioms sharp_theta
#print axioms sharp_psi

end EHReflect.Resolution.Sharp
