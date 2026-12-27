import EHReflect.FractionLocal
import EHReflect.FractionRamp

/-! Concentration under the positive product measure, including both endpoint regions. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {H : ℝ → ℝ → ℝ} {C ε : ℝ}

theorem sectionBound (he : 0 < ε) (hC : 0 ≤ C) (hh : Continuous (Function.uncurry H))
    (hm : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, H r t ≤ C)
    (hz : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, 2*ε^4 < |V r-V t| → H r t = 0)
    {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) : mean (H r) ≤ 16*C*envelope ε r := by
  have hc := envelopeNN he r
  have hu (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : pdf t*H r t ≤ 8*C := by
    exact (mul_le_mul_of_nonneg_left (hm _ hr _ ht) (pdfNN _)).trans
      (mul_le_mul_of_nonneg_right (pdfUpper t ht) hC)
  have ha (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (hn : t ∉ Icc (r-envelope ε r) (r+envelope ε r)) :
      pdf t*H r t = 0 := by
    rw [hz _ hr _ ht,mul_zero]
    by_contra! h
    have hb := abs_le.mp (closeBound hr ht he h)
    exact hn ⟨by linarith [hb.2],by linarith [hb.1]⟩
  exact (localIntegral zero_le_one (by linarith only [hc]) (by positivity)
    (pdfCont.mul (sectionCont hh r)) hu ha).trans (by apply le_of_eq;ring)

theorem strip (he : 0 < ε) (hC : 0 ≤ C) (hh : Continuous (Function.uncurry H))
    (hm : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, H r t ≤ C)
    (hz : ∀ r ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, 2*ε^4 < |V r-V t| → H r t = 0) :
    joint H ≤ 4608*C*ε^2 := by
  have hu (r : ℝ) (hr : r ∈ Icc (0:ℝ) 1) :
      pdf r*mean (H r) ≤ 128*C*envelope ε r := by
    refine (mul_le_mul_of_nonneg_left (sectionBound he hC hh hm hz hr) (pdfNN r)).trans ?_
    refine (mul_le_mul_of_nonneg_right (pdfUpper r hr)
      (mul_nonneg (by positivity) (envelopeNN he _))).trans ?_
    apply le_of_eq;ring
  refine (intervalIntegral.integral_mono_on zero_le_one
    ((pdfCont.mul (mean_param hh)).intervalIntegrable _ _)
    ((envelopeInt he).const_mul (128*C)) hu).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (envelopeCost he) (by positivity : 0 ≤ 128*C)).trans
    (by apply le_of_eq;ring)

#print axioms sectionBound
#print axioms strip
end EHReflect.Fractional
