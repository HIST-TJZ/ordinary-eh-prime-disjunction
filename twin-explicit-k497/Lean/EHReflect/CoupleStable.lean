import EHReflect.CoupleInterior
import EHReflect.FoldConclusion

/-! Use the pointwise defect estimate before incurring any loss from summing by grade. -/
noncomputable section
namespace EHReflect.Resolution.Coupling
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Moments Path Short Weighted Contraction Moments.Balanced

theorem stable {m : ℕ} {C : ℝ} {f : Parts → ℝ} (h : Depth m)
    (hm : 2 ≤ m) (hf : AllTests f) (hs : SymmetricTest f) (hC : 0 ≤ C)
    (he : Almost (fun t => |error f t| ≤ C))
    (hd : Almost (fun t => |error (error f) t| ≤ C*width m))
    {w : Word} (hw : 0 < w.length) (hp : 0 ∉ w)
    {G b : ℕ} (hu : Up 2 (grade w:ℝ) G) (hr : w.length ≤ 2^b) (hg : G ≤ 2^b) :
    |integralMom f w - f [1]| ≤ 64*(grade w:ℝ)^2*(2^b)^2*(charge*C*width m) := by
  obtain ⟨n,hn,hu'⟩ := h
  have hx : Balanced.cap C (width m) (n+n) ≤ charge*C*width m :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hu' hC) (width_pos hm).le
  have he' := Balanced.all hf hs (width_pos hm) hC he hd hn
  have hm' := width_pos hm
  have hu'' : (grade w:ℝ) ≤ 2^G := by simpa only [zpow_natCast] using hu.hi
  refine (Coupled.ranked hf hs (by unfold Balanced.cap;positivity) he' hw hp hu'' hr hg).trans ?_
  exact mul_le_mul_of_nonneg_left hx (by positivity)

#print axioms stable

end EHReflect.Resolution.Coupling
