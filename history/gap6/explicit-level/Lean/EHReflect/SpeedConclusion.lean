import EHReflect.SpeedUse
import EHReflect.SpeedContract

/-! A single explicit ordinary level suffices. All powers of natural numbers are kept symbolic until the last small comparison. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

open StandardProblem

theorem positionEq (d : ℕ) : position (2^d) = 2^(d*11264) := by
  rw [position,fineIndex,← pow_mul,← pow_mul]

theorem inflatePosition {d e : ℕ} (h : d*11264+2 ≤ e) :
    2*position (2^d)+2 ≤ 2^e := by
  have hp : 1 ≤ (2:ℕ)^(d*11264) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [positionEq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) h)
  rw [pow_add]
  omega

theorem Params.sufficient {j k J L r a d e : ℕ} (h : Params L r a d) (f : Front j k J L)
    (he : d*11264+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (inflatePosition he) (h.reached f)

theorem selection : Params 66168342713 595515090517 40 794020122000 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem fourth_result : FixedResult fourthLevel :=
  selection.sufficient Tilt.front (e:=2^53) (by decide)

theorem fourth_theta (he : ThetaAt fourthLevel) : CentralPair ∧ GapOrSums :=
  fourth_result.2.2 _ le_rfl fourth_result.2.1 (Or.inl he)

theorem fourth_psi (he : PsiAt fourthLevel) : CentralPair ∧ GapOrSums :=
  fourth_result.2.2 _ le_rfl fourth_result.2.1 (Or.inr he)

#print axioms inflatePosition
#print axioms Params.sufficient
#print axioms selection
#print axioms fourth_result
#print axioms fourth_theta
#print axioms fourth_psi

end EHReflect.Resolution.Speed
