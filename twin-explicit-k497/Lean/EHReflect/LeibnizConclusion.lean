import EHReflect.LeibnizActual
import EHReflect.LeibnizContract

/-! A sufficient exponent using the exact product differentiation bound. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Account 547 476 5604 4028 64402 99343 163949 1749 5288 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem selection : Shape 547 476 5604 1749 5288 1715 15466 14 11 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem leibniz_result : FixedResult leibnizLevel :=
  Leibniz.sufficient account selection Beta.face (e:=257794) (by decide)

theorem leibniz_theta (he : ThetaAt leibnizLevel) : CentralPair ∧ GapOrSums :=
  leibniz_result.2.2 _ le_rfl leibniz_result.2.1 (Or.inl he)

theorem leibniz_psi (he : PsiAt leibnizLevel) : CentralPair ∧ GapOrSums :=
  leibniz_result.2.2 _ le_rfl leibniz_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms leibniz_result
#print axioms leibniz_theta
#print axioms leibniz_psi

end EHReflect.Resolution.Leibniz
