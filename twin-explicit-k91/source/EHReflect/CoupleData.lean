import EHReflect.CoupleBill

/-! Include the rank bound in the moment estimate. -/
noncomputable section
namespace EHReflect.Resolution.Coupling
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Opposite Separate

variable {β : Type*}

structure Core (v : Ultrafilter ℕ) (T : Tables β) (s : Bool)
    (m z G q a : ℕ) (c : Parts → ℝ) : Prop where
  family : ∃ B, Family v (samples (T.switched (2^z)) (choice s) (choice (!s))
    (width (2^m)) (joint m z)) B c
  basic : AllTests c
  even : ∀ {l : Word}, 0 < l.length → 0 ∉ l → Even l.length →
    Up 2 (grade l:ℝ) G → l.length ≤ 2^a → integralMom c l ≤ Four.dy q

def Together (v : Ultrafilter ℕ) (T : Tables β) (m z G q a : ℕ) :=
  ∀ s, ∃ c, Core v T s m z G q a c

end EHReflect.Resolution.Coupling
