import EHReflect.TowerHeight
import EHReflect.TowerContract

/-! An ordinary fixed level expressed as a four-fold power of two. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

open StandardProblem

theorem powerClaim (e L : ℕ) (he : e = 2*L) (h : FixedResult (sufficient L)) :
    FixedResult (1 - 1/((2^(2^(2^e)):ℕ):ℝ)) := by
  rw [he]
  exact h

theorem tower_result : FixedResult towerLevel :=
  powerClaim (2^37) (2^36) (by decide) frontExample.sufficientLevel

theorem tower_claim : TowerClaim := tower_result

theorem tower_theta (he : ThetaAt towerLevel) : CentralPair ∧ GapOrSums :=
  tower_result.2.2 _ le_rfl tower_result.2.1 (Or.inl he)

theorem tower_psi (he : PsiAt towerLevel) : CentralPair ∧ GapOrSums :=
  tower_result.2.2 _ le_rfl tower_result.2.1 (Or.inr he)

#print axioms towerLevel
#print axioms tower_result
#print axioms tower_claim
#print axioms tower_theta
#print axioms tower_psi

end EHReflect.Resolution.Tower
