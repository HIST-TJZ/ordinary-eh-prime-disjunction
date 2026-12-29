import EHReflect.LocalActual
import EHReflect.LocalContract

/-! A sufficient exponent using localized quotient control on the switched boards. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Lattice

open StandardProblem Separate

theorem account : Coupling.Account 121 124 772 969 15459 23136 38799 1554 1209 14 := by
  exact ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩,by decide,by decide⟩

theorem selection : Mesh 121 124 772 1554 1209 1161 10480 14 1553 542 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem localize_result : FixedResult localizeLevel :=
  Localize.sufficient account selection Localize.face (e:=62018) (by decide)

theorem localize_theta (he : ThetaAt localizeLevel) : CentralPair ∧ GapOrSums :=
  localize_result.2.2 _ le_rfl localize_result.2.1 (Or.inl he)

theorem localize_psi (he : PsiAt localizeLevel) : CentralPair ∧ GapOrSums :=
  localize_result.2.2 _ le_rfl localize_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms localize_result
#print axioms localize_theta
#print axioms localize_psi

end EHReflect.Resolution.Localize
