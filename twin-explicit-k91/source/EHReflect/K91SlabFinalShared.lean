import EHReflect.K91SlabSliceShared
import EHReflect.K91SlabActivePoint
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Four EHReflect.Arithmetic EHReflect.Resolution.K91Hybrid Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
  {σ C : ℝ} {a : Parts→ℝ}
theorem slab_active_cap (hf : Family u (Lower91.samplesGeneric R first last Arithmetic.Frozen91.fine (f:ℝ) σ) C a)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (ho : ∀ᶠ i in (u:Filter ι),Ordered (R i) first last)
    (hσ:0<σ) (hr:50*σ*rankFactor 2≤1)
    (ha : AllTests a) (hSym : SymmetricTest a) (M : ℝ)
    (hS : ∀ j<52, ∀ (k i : ℕ), i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t| ≤ (delta:ℝ))
    (hD : ∀ j<52, ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t| ≤ (delta:ℝ))
    (h0 : a [1]=0) (k : ℕ) (hk:k=1∨k=2) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval ((orientedActive (d:ℝ) (t:ℝ) (tau:ℝ)).indicator
        (marked first last (f:ℝ) 2 (if k=1 then (fun _=>1) else List.prod))) ≤
      if k=1 then (LUpper:ℝ) else (JUpper:ℝ) := by
  have hslab : ∀ j<52, ∀ o : Bool, ∀ ε>0, ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore (slabMask j o) k) ≤
      (if k=1 then (slabLow j (slabC j) (slabN j):ℝ) else (slabWeighted j (slabC j) (slabN j):ℝ))/2+ε :=
    fun j hj o =>slab_slice_cap hf hp hs ho hσ hr ha hSym M j hj (hS j hj) (hD j hj) h0 o k hk
  have hregS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤(delta:ℝ) := by
    intro k i hi hk
    exact hS 0 (by decide) k i hi (hk.trans (by decide : 7≤slabN 0+5))
  have hregD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤(delta:ℝ) := by
    intro k i h1 hi hk
    exact hD 0 (by decide) k i h1 hi (hk.trans (by decide : 7≤slabN 0+5))
  have hreg := regular_slice_cap hf hp hs hσ hr ha hSym M hregS hregD h0 k hk
  filter_upwards [hp,slab_aggregate hp hs k hk hslab hreg] with i hi h
  exact (Row.mono hi (fun b _=>active_point ((R i).point b) k hk)).trans h



#print axioms slab_active_cap
end EHReflect.Resolution.K91
