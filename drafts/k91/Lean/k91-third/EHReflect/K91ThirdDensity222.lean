import EHReflect.K91ThirdExact222
import EHReflect.DensitySign
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0

theorem density_grade9_222 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |integralMom a [2,2,2]| ≤ (1547/3:ℝ)*δ := by
  have h := third_grade9_abs (signed_all ha M) (signed_sym hs M) hδ hS hD
  have h' := odd_moment ha M (w:=[2,2,2]) (by decide) (by decide)
  rw [h0,sub_zero] at h'
  rw [h']
  exact h

theorem density_grade9_raw222 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |∫ t, (t.getD 0 0 * t.getD 1 0 * t.getD 2 0)^2 * a t ∂simplex 2 1| ≤ (1547/(3*5040):ℝ)*δ := by
  have h := density_grade9_222 ha hs M hδ hS hD h0
  have he : integralMom a [2,2,2] =
      5040*(∫ t, (t.getD 0 0 * t.getD 1 0 * t.getD 2 0)^2 * a t ∂simplex 2 1) := by
    unfold integralMom raw weight grade
    norm_num
    simp only [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [simplex_ae 2 1] with t ht
    rcases t with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
    · simp at ht
    · simp at ht
    · simp at ht
    · simp only [mon,term,List.getD_cons_zero,List.getD_cons_succ,List.tail_cons]
      norm_num [Nat.factorial]
      ring
  rw [he,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤5040)] at h
  linarith only [h]

#print axioms density_grade9_raw222
end
end EHReflect.Moments
