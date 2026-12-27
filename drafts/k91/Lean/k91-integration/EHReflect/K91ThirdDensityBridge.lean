import EHReflect.K91ThirdNumericBridge
import EHReflect.K91ThirdDensityGeneral
noncomputable section
namespace EHReflect.Resolution.K91
open EHReflect.Moments EHReflect.Moments.Coupled
open Finset MeasureTheory Set Filter
set_option maxHeartbeats 2000000

theorem slabDen_real (n : ℕ) : (slabDen n:ℝ)=slabNorm91 n := by
  unfold slabDen slabNorm91
  push_cast
  ring

theorem density_cap3 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hn : 2 ≤ n)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t| ≤ δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t| ≤ δ)
    (h0 : a [1]=0) :
    |integralMom a [2,2,n]|≤(cap3 (n+7):ℝ)*δ := by
  have h := density_general_22n91 ha hs M hδ n hn hS hD h0
  refine h.trans ?_
  have he := mul_le_mul_of_nonneg_right (cap3_real n) hδ
  convert he using 1
  ring

theorem density_slab_cap {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) (hn : 2 ≤ n)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t| ≤ δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t| ≤ δ)
    (h0 : a [1]=0) :
    |∫ t,(t.getD 0 0)^2*(t.getD 1 0)^2*(t.getD 2 0)^n*a t ∂simplex 2 1|
      ≤(cap3 (n+7):ℝ)*δ/(slabDen n:ℝ) := by
  have h := density_cap3 ha hs M hδ n hn hS hD h0
  rw [normalized_slab91,abs_mul,abs_of_nonneg (by unfold slabNorm91;positivity)] at h
  rw [slabDen_real]
  exact (le_div_iff₀ (by unfold slabNorm91;positivity)).mpr (by simpa only [mul_comm] using h)
#print axioms slabDen_real
#print axioms density_cap3
#print axioms density_slab_cap
end EHReflect.Resolution.K91
