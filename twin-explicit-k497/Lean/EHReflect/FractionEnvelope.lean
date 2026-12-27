import EHReflect.FractionInverse

/-! A rational envelope for the allowed interval in the second variable, integrable at the required scale. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

def ramp (ε r : ℝ) := 18*ε^3/(ε+r)^2
def envelope (ε r : ℝ) := ramp ε r + ramp ε (1-r)

variable {r t z ε : ℝ}

theorem rampNN (he : 0 < ε) (r : ℝ) : 0 ≤ ramp ε r := by unfold ramp;positivity

theorem envelopeNN (he : 0 < ε) (r : ℝ) : 0 ≤ envelope ε r :=
  add_nonneg (rampNN he _) (rampNN he _)

theorem scaleBound {d : ℝ} (he : 0 < ε) (hz : 0 ≤ z) (hd : 0 ≤ d)
    (hshort : d ≤ 2*ε) (hedge : d*z^3 ≤ 16*ε^4) : d ≤ ramp ε z := by
  rw [ramp,le_div_iff₀ (by positivity)]
  rcases le_total z (2*ε) with h|h
  · have hh := pow_le_pow_left₀ (show 0 ≤ ε+z by positivity)
      (show ε+z ≤ 3*ε by linarith) 2
    exact (mul_le_mul hshort hh (sq_nonneg _) (by positivity)).trans_eq (by ring)
  · have hh := pow_le_pow_left₀ (show 0 ≤ ε+z by positivity)
      (show ε+z ≤ 3*z/2 by linarith) 2
    have hl := mul_le_mul_of_nonneg_left hh hd
    apply le_of_mul_le_mul_right _ (show 0 < 2*ε by positivity)
    have ha := mul_le_mul_of_nonneg_left h (show 0 ≤ d*(3*z/2)^2 by positivity)
    linarith only [mul_le_mul_of_nonneg_right hl (show 0 ≤ 2*ε by positivity),ha,hedge]

theorem closeBound (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) (hh : |V r-V t| ≤ 2*ε^4) : |r-t| ≤ envelope ε r := by
  have hshort := inverseShort hr ht he hh
  have hedge := inverseEdge hr ht hh
  have hh' {z : ℝ} (hz : 0 ≤ z) (hhz : z ≤ 2*(r*(1-r))) :
      |r-t| ≤ ramp ε z := by
    apply scaleBound he hz (abs_nonneg _) hshort
    have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hhz 3) (abs_nonneg (r-t))
    linarith only [h₁,hedge]
  rcases le_total r (1/2) with h|h
  · have h₁ := mul_le_mul_of_nonneg_left h hr.1
    exact (hh' hr.1 (by linarith only [h₁])).trans (le_add_of_nonneg_right (rampNN he _))
  · have h₁ := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hr.2)
    exact (hh' (sub_nonneg.mpr hr.2) (by linarith only [h₁])).trans
      (le_add_of_nonneg_left (rampNN he _))

#print axioms rampNN
#print axioms envelopeNN
#print axioms scaleBound
#print axioms closeBound
end EHReflect.Fractional
