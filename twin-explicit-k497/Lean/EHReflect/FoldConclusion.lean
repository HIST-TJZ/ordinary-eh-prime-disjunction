import EHReflect.FoldActual
import EHReflect.FoldContract

/-! A sufficient exponent using the reflected interval recurrence. -/
noncomputable section
namespace EHReflect.Resolution.Contraction
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Book 373 365 2811 2985 47716 71521 119441 1749 5288 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem selection : Shape 373 365 2811 1749 5288 1715 15466 14 11 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem contraction_result : FixedResult contractionLevel :=
  Contraction.sufficient account selection Beta.face (e:=191042) (by decide)

theorem contraction_theta (he : ThetaAt contractionLevel) : CentralPair ∧ GapOrSums :=
  contraction_result.2.2 _ le_rfl contraction_result.2.1 (Or.inl he)

theorem contraction_psi (he : PsiAt contractionLevel) : CentralPair ∧ GapOrSums :=
  contraction_result.2.2 _ le_rfl contraction_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms contraction_result
#print axioms contraction_theta
#print axioms contraction_psi

end EHReflect.Resolution.Contraction
