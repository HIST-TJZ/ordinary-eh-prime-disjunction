import EHReflect.OppositeCert
import EHReflect.DoubleContract

/-! A single explicit ordinary level suffices. All powers of natural numbers are kept symbolic until the last small comparison. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

open StandardProblem

theorem positionEq (d : ℕ) : position (2^d) = 2^(d*1600000) := by
  rw [position,fineIndex,← pow_mul,← pow_mul]

theorem inflatePosition {d e : ℕ} (h : d*1600000+2 ≤ e) :
    2*position (2^d)+2 ≤ 2^e := by
  have hp : 1 ≤ (2:ℕ)^(d*1600000) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  rw [positionEq]
  refine le_trans ?_ (pow_le_pow_right₀ (by decide) h)
  rw [pow_add]
  omega

theorem sufficient {j k J L r i d e : ℕ} (h : Size L r i d) (f : Front j k J L)
    (he : d*1600000+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (inflatePosition he) (reached h f)

theorem double_result : FixedResult doubleLevel :=
  sufficient Tilt.selection Tilt.front (e:=2^97) (by decide)

theorem double_theta (he : ThetaAt doubleLevel) : CentralPair ∧ GapOrSums :=
  double_result.2.2 _ le_rfl double_result.2.1 (Or.inl he)

theorem double_psi (he : PsiAt doubleLevel) : CentralPair ∧ GapOrSums :=
  double_result.2.2 _ le_rfl double_result.2.1 (Or.inr he)

#print axioms inflatePosition
#print axioms sufficient
#print axioms double_result
#print axioms double_theta
#print axioms double_psi

end EHReflect.Resolution.Opposite
