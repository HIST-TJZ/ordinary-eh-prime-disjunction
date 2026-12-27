import EHReflect.RadiusRetain
noncomputable section
namespace EHReflect.Resolution.ABudgetNat
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Weighted Opposite Separate
open Alternate Radius Mirror Geo StandardProblem SizedLimit
variable {β : Type*}

structure Core (v : Ultrafilter ℕ) (T : Tables β) (s : Bool)
    (m z G q a : ℕ) (c : Parts → ℝ) : Prop where
  family : ∃ B, Family v (samples (T.switched z) (choice s) (choice (!s))
    (width m) (width m+2*band z)) B c
  basic : AllTests c
  even : ∀ {l : Word}, 0 < l.length → 0 ∉ l → Even l.length →
    Up 2 (grade l:ℝ) G → l.length ≤ 2^a → integralMom c l ≤ Four.dy q

def Together (v : Ultrafilter ℕ) (T : Tables β) (m z G q a : ℕ) :=
  ∀ s, ∃ c, Core v T s m z G q a c

def RetainGate (m z G q a L j k J : ℕ) : Prop :=
  ∀ {p : ℕ} {β : Type*} {v : Ultrafilter ℕ} {T : Tables β},
    Evidence v numericRates (rad (posIndex p)) T →
    Together v T m z G q a →
    Bend (sym j) 8192 →
    Bend (Four.approximant k) 8192 →
    k ≤ j →
    Down 2 (gap j k J) (-L) →
    (∀ s, UpperRanks v (T.switched z) (choice s) (choice (!s))
      (gap j k J/400) (2*band z) Sharp.allowance) →
    (∀ s, ∀ i ∈ range (L+1), UpperRanks v (T.switched z) (choice s) (choice (!s))
      (guard i) (2*band z) Sharp.allowance) →
    Tendsto (fun i => (T.switched z i).eval (blend j k)) v (𝓝 1) →
    (∀ᶠ i in (v : Filter ℕ), (T.switched z i).eval (Mirror.small j k J) ≤ 3/16) →
    ∀ᶠ i in (v : Filter ℕ), 5/16 ≤ (trim (gap j k J) (T.switched z i)).eval (blend j k)


end EHReflect.Resolution.ABudgetNat
