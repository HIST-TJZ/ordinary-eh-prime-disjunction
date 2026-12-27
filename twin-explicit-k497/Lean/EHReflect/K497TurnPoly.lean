import EHReflect.K497BoundaryNorm
import EHReflect.ABudgetCurvatureBoxes
import EHReflect.RadiusSharpProfileJet
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def turnPoly (x : ℝ) := (x+1/2)*D 2 Real.smoothTransition x+2*D 1 Real.smoothTransition x
theorem turnPoly_eq (x : ℝ) : turnPoly x=deriv (deriv Four.turn) (x+1/2) := by
  change _=D 2 Four.turn (x+1/2)
  rw [Radius.turnDerivative 1]
  unfold turnPoly
  norm_num
end EHReflect.Resolution.ABudget
