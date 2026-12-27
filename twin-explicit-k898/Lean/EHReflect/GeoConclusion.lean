import EHReflect.GeoUse
import EHReflect.GeoContract

/-! A positive geometric polynomial gives a denominator whose base-two logarithm fits in 63 bits. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open StandardProblem

theorem Choice.sufficient {j k J L r a d e : ℕ} (h : Choice L r a d) (f : Front j k J L)
    (he : d*1600000+2 ≤ e) : FixedResult (1 - 1/((2^e:ℕ):ℝ)) :=
  enlarge (inflatePosition he) (h.reached f)

theorem selection : Choice 66168342713 595515090517 40 2514397047545 :=
  ⟨by decide,by decide,by decide,by decide⟩

theorem polynomial_result : FixedResult polynomialLevel :=
  selection.sufficient Tilt.front (e:=2^62) (by decide)

theorem polynomial_theta (he : ThetaAt polynomialLevel) : CentralPair ∧ GapOrSums :=
  polynomial_result.2.2 _ le_rfl polynomial_result.2.1 (Or.inl he)

theorem polynomial_psi (he : PsiAt polynomialLevel) : CentralPair ∧ GapOrSums :=
  polynomial_result.2.2 _ le_rfl polynomial_result.2.1 (Or.inr he)

#print axioms Choice.sufficient
#print axioms selection
#print axioms polynomial_result
#print axioms polynomial_theta
#print axioms polynomial_psi

end EHReflect.Resolution.Geo
