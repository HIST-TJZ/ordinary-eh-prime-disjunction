import EHReflect.K91SlabPriceShared
import EHReflect.K91SlabFiniteMerged
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect EHReflect.Limit EHReflect.Moments EHReflect.Four EHReflect.Arithmetic EHReflect.Resolution.K91Hybrid Filter Topology MeasureTheory Finset Set
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

theorem regular_integral {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    (∫ l, a l*regularTest l ∂simplex 2 1) ≤ (1547/(3*5040):ℝ)*δ := by
  have h:=density_grade9_raw222 ha hs M hδ hS hD h0
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  apply integral_congr_ae
  filter_upwards [simplex_ae 2 1] with l hl
  obtain ⟨x,y,z,rfl⟩:=triple_of_length hl.1
  simp [regularTest]
  ring


theorem slab_integral {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ) (j : ℕ) (hj:j<52)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t| ≤ δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ slabN j+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t| ≤ δ)
    (h0 : a [1]=0) :
    (∫ l,a l*slabTest j l ∂simplex 2 1)≤(cap3 (slabN j+7):ℝ)*δ := by
  have hn : 2≤slabN j := (slabCells j hj).2.2.1
  have h:=density_cap3 ha hs M hδ _ hn hS hD h0
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
  rw [normalized_slab91,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with l
  unfold slabTest slabG
  rw [slabNormLocal_eq]
  ring



#print axioms regular_integral
#print axioms slab_integral
end EHReflect.Resolution.K91
