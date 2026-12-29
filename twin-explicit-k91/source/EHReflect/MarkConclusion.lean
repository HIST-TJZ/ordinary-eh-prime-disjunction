import EHReflect.MarkActual
import EHReflect.MarkContract

/-! A sufficient exponent from the squared prime mark in the mixed tail. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem

theorem face : Plan 4834 4832 5024 14891 :=
  ⟨by decide,Fifth.payment (D:=134),Marked.paid (by decide) (by decide),by decide⟩

theorem selection : Adjacent.Good 14891 140119 18 46991 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem marked_result : FixedResult markedLevel :=
  sufficient selection face (e:=529306626) (by decide)

theorem marked_theta (he : ThetaAt markedLevel) : CentralPair ∧ GapOrSums :=
  marked_result.2.2 _ le_rfl marked_result.2.1 (Or.inl he)

theorem marked_psi (he : PsiAt markedLevel) : CentralPair ∧ GapOrSums :=
  marked_result.2.2 _ le_rfl marked_result.2.1 (Or.inr he)

#print axioms face
#print axioms selection
#print axioms marked_result
#print axioms marked_theta
#print axioms marked_psi

end EHReflect.Resolution.Marked
