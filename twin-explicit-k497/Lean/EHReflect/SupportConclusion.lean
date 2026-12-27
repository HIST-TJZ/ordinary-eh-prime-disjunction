import EHReflect.SupportActual
import EHReflect.SupportContract

/-! A sufficient exponent from the support-aware fourth moment and product cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Support
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem support_result : FixedResult supportLevel :=
  sufficient Marked.selection Marked.face (e:=93230146) (by decide)

theorem support_theta (he : ThetaAt supportLevel) : CentralPair ∧ GapOrSums :=
  support_result.2.2 _ le_rfl support_result.2.1 (Or.inl he)

theorem support_psi (he : PsiAt supportLevel) : CentralPair ∧ GapOrSums :=
  support_result.2.2 _ le_rfl support_result.2.1 (Or.inr he)

#print axioms support_result
#print axioms support_theta
#print axioms support_psi

end EHReflect.Resolution.Support
