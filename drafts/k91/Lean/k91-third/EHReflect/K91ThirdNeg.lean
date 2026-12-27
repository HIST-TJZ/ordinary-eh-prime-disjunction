import EHReflect.K91ThirdMoments
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section

theorem allTests_neg91 {f : Parts→ℝ} (hf : AllTests f) : AllTests (-f) := by
  intro k
  obtain ⟨B,hB,h⟩ := (hf k).bd
  exact ⟨(hf k).meas.neg,B,hB,fun l hl hb => by simpa only [Pi.neg_apply,abs_neg] using h l hl hb⟩

theorem symmetric_neg91 {f : Parts→ℝ} (hs : SymmetricTest f) : SymmetricTest (-f) := by
  intro l k h
  simp only [Pi.neg_apply,hs l k h]

theorem defect_neg91 (i : ℕ) (f : Parts→ℝ) : defect i (-f) = -defect i f := by
  funext l
  simp only [defect,branch,mark,Pi.neg_apply,intervalIntegral.integral_neg,mul_neg]
  ring

theorem error_neg91 (f : Parts→ℝ) : error (-f) = -error f := defect_neg91 0 f
theorem side_neg91 (f : Parts→ℝ) : side (-f) = -side f := defect_neg91 1 f

theorem integralMom_neg91 (f : Parts→ℝ) (w : Word) : integralMom (-f) w = -integralMom f w := by
  simp only [integralMom,raw,Pi.neg_apply,mul_neg,integral_neg]

theorem thirdF_neg91 (f : Parts→ℝ) (w : Word) : thirdF91 (-f) w = -thirdF91 f w := by
  simp only [thirdF91,integralMom_neg91,Pi.neg_apply]
  ring

#print axioms defect_neg91
#print axioms thirdF_neg91
end
end EHReflect.Moments
