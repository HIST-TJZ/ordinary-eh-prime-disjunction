import EHReflect.BetaActual
import EHReflect.BetaContract

/-! A sufficient exponent from the fractional reference inequality. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open StandardProblem Separate

theorem account : Ledger 1000 824 11400 7330 116600 179031 299900 1749 5288 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem selection : Shape 1000 824 11400 1749 5288 1715 15466 14 11 := by
  exact ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩

theorem beta_result : FixedResult betaLevel :=
  Beta.sufficient account selection Beta.face (e:=469122) (by decide)

theorem beta_theta (he : ThetaAt betaLevel) : CentralPair ∧ GapOrSums :=
  beta_result.2.2 _ le_rfl beta_result.2.1 (Or.inl he)

theorem beta_psi (he : PsiAt betaLevel) : CentralPair ∧ GapOrSums :=
  beta_result.2.2 _ le_rfl beta_result.2.1 (Or.inr he)

#print axioms account
#print axioms selection
#print axioms beta_result
#print axioms beta_theta
#print axioms beta_psi

end EHReflect.Resolution.Beta
