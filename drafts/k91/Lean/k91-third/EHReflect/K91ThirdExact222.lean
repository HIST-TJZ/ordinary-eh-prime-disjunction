import EHReflect.K91ThirdLP
import EHReflect.K91ThirdNeg
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0

theorem third_grade9_abs {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ) :
    |thirdF91 f [2,2,2]|≤(1547/3:ℝ)*δ := by
  have h1 := third_grade9_lower hf hs hδ hS hD
  have h2 := third_grade9_lower (f := -f) (allTests_neg91 hf) (symmetric_neg91 hs) hδ
    (by simpa only [error_neg91,defect_neg91,Pi.neg_apply,abs_neg] using hS)
    (by simpa only [error_neg91,side_neg91,defect_neg91,Pi.neg_apply,abs_neg] using hD)
  rw [thirdF_neg91,neg_neg] at h2
  exact abs_le.mpr ⟨by linarith only [h1],h2⟩

#print axioms third_grade9_abs
end
end EHReflect.Moments
