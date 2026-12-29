import EHReflect.K91SlabIntegralShared
import EHReflect.K91SlabGenericTransport
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Four EHReflect.Arithmetic EHReflect.Resolution.K91Hybrid Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι→Row β Pair}
  {σ C : ℝ} {a : Parts→ℝ}

theorem slab_slice_cap (hf : Family u (Lower91.samplesGeneric R first last Arithmetic.Frozen91.fine (f:ℝ) σ) C a)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (ho : ∀ᶠ i in (u:Filter ι),Ordered (R i) first last)
    (hσ:0<σ) (hr:50*σ*rankFactor 2≤1)
    (ha : AllTests a) (hSym : SymmetricTest a) (M : ℝ)
    (j : ℕ) (hj:j<52)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t| ≤ (delta:ℝ))
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t| ≤ (delta:ℝ))
    (h0 : a [1]=0) (o : Bool) (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore (slabMask j o) k) ≤
        (if k=1 then (slabLow j (slabC j) (slabN j):ℝ) else (slabWeighted j (slabC j) (slabN j):ℝ))/2+ε := by
  have hδ : 0≤(delta:ℝ) := by norm_num [delta,f]
  have ht := Lower91.exact_rank hf hs hσ hr (slabTest_cont j)
  have hi := slab_integral ha hSym M hδ j hj hS hD h0
  let P := if k=1 then lowPrice j else weightedPrice j
  have hP : 0≤P := by unfold P;split <;> first | exact (lowPrice_pos j).le | exact (weightedPrice_pos j).le
  have hc := mul_le_mul_of_nonneg_left hi hP
  have hPeq := slabPrice_exact j k hk
  change P*((cap3 (slabN j+7):ℝ)*(delta:ℝ))=_ at hPeq
  rw [hPeq] at hc
  apply eventually_approx_cap ht P 1 _ hc ε he
  intro η hη
  simpa [P] using slab_row_approxGeneric91 hp hs ho j hj o k hk η hη

theorem regular_slice_cap (hf : Family u (Lower91.samplesGeneric R first last Arithmetic.Frozen91.fine (f:ℝ) σ) C a)
    (hp : ∀ᶠ i in (u:Filter ι),(R i).Pos) (hs : unitRows u R first)
    (hσ:0<σ) (hr:50*σ*rankFactor 2≤1)
    (ha : AllTests a) (hSym : SymmetricTest a) (M : ℝ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤(delta:ℝ))
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤(delta:ℝ))
    (h0 : a [1]=0) (k : ℕ) (hk:k=1∨k=2) (ε : ℝ) (he:0<ε) :
    ∀ᶠ i in (u:Filter ι),
      (R i).eval (maskedCore regularMask k) ≤ (if k=1 then (regLow:ℝ) else (regWeighted:ℝ))+ε := by
  have hδ : 0≤(delta:ℝ) := by norm_num [delta,f]
  have ht := Lower91.exact_rank hf hs hσ hr regularTest_cont
  have hi := regular_integral ha hSym M hδ hS hD h0
  let P := if k=1 then regLowPrice else regWeightedPrice
  have hP : 0≤P := by
    unfold P regLowPrice regWeightedPrice
    have:=cutP_pos
    split <;> positivity
  have hc := mul_le_mul_of_nonneg_left hi hP
  have heq:=regularPrice_exact k hk
  change P*((1547/(3*5040):ℝ)*(delta:ℝ))=_ at heq
  rw [heq] at hc
  apply eventually_approx_cap ht P (if k=1 then 2 else 1) _ hc ε he
  intro η hη
  simpa [P] using regular_row_approxGeneric91 hp hs k hk η hη



#print axioms slab_slice_cap
#print axioms regular_slice_cap
end EHReflect.Resolution.K91
