import EHReflect.ABudgetCurvatureFinish
import EHReflect.ABudgetSized4HalfBoost
import EHReflect.ShortPrice

/-! At each fixed physical width the high derivative norm only sets the starting point of the estimate. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15Base
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz

def curvature (_j : ℕ) : ℝ := 520
theorem reverse_low (j : ℕ) (hj : j=2∨j=3) : SmoothCost 2 (curvature j) (reversePower j) :=
  ABudget.reverseSmooth520 hj

def scale : ℝ := 2^11
def shieldRate : ℝ := 101/50
def leadingRate (D : ℝ) :=
  (scale⁻¹*(3*SizedLimit.cap4half D) + scale*(4*shieldRate))*shieldRate

theorem scale_pos : 0 < scale := by unfold scale; positivity

theorem lead_nn (D : ℝ) : 0 ≤ leadingRate D := by
  have := scale_pos
  unfold leadingRate SizedLimit.cap4half shieldRate
  positivity

def fraction (B : ℝ) := 1/(1+envelopeRate B shieldCost)
def totalRate (D B : ℝ) := leadingRate D + fraction B * envelopeRate B shieldCost


theorem part_pos (B : ℝ) : 0 < fraction B := by
  have := envelopeRate_nn shieldBound B
  unfold fraction
  positivity

theorem part_paid (B : ℝ) : fraction B * envelopeRate B shieldCost ≤ 1 := by
  have h := envelopeRate_nn shieldBound B
  rw [fraction,one_div,inv_mul_le_iff₀ (by linarith : 0 < 1 + envelopeRate B shieldCost)]
  linarith

#print axioms reverse_low
#print axioms scale_pos
#print axioms lead_nn
#print axioms part_pos
#print axioms part_paid

end EHReflect.Resolution.ABudgetRate15Base
