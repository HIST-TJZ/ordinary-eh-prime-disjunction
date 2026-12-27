import EHReflect.K497BillsClosed
import EHReflect.GapTwoK898Both
noncomputable section
namespace StandardProblem
open EHReflect EHReflect.Resolution.K497Integration
theorem gap2_497_both {θ : ℝ}
    (hl : 1-1/((2^497:ℕ):ℝ)≤θ) (hu : θ<1)
    (h : ThetaAt θ ∨ PsiAt θ) : GapTwo ∨ (BothSides ∧ AllEvenNear) :=
  strengthen ((K497_closed.2.2 θ hl hu h).2)
#print axioms gap2_497_both
end StandardProblem
