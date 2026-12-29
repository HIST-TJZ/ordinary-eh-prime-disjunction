import EHReflect.K91GlobalFromRef
import EHReflect.MaskFrozenRef91

noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Filter Topology
open Resolution Resolution.K91Hybrid StandardProblem

theorem eventual_not_bad91 (he : EHAt (2 ^ 91)) :
    ∀ᶠ (N : ℕ) in atTop, ¬Bad N :=
  eventual_not_bad_from_ref91 he MaskFourier91.frozen_reference_cap

theorem fixed_gap2_91 {θ : ℝ} (hl : 1 - 1 / ((2 ^ 91 : ℕ) : ℝ) ≤ θ)
    (hu : θ < 1) (h : ThetaAt θ ∨ PsiAt θ) :
    GapTwo ∨ (StandardProblem.BothSides ∧ StandardProblem.AllEvenNear) :=
  fixed_gap2_from_ref91 MaskFourier91.frozen_reference_cap hl hu h

#print axioms eventual_not_bad91
#print axioms fixed_gap2_91
end EHReflect.Arithmetic.Frozen91
