import EHReflect.K91ThirdGeneral
import EHReflect.DensitySign
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset Coupled
noncomputable section
set_option maxHeartbeats 0

def slabNorm91 (n : ℕ) : ℝ :=
  ((n:ℝ)+1)*(n+2)*(n+3)*(n+4)*(n+5)*(n+6)/4

theorem normalized_slab91 (a : Parts→ℝ) (n : ℕ) :
    integralMom a [2,2,n] =
      slabNorm91 n * ∫ t, (t.getD 0 0)^2*(t.getD 1 0)^2*(t.getD 2 0)^n*a t ∂simplex 2 1 := by
  have hgrade : grade [2,2,n]-1=n+6 := by simp [grade]; omega
  unfold integralMom raw weight
  rw [hgrade]
  change ((n+6).factorial:ℝ)*(∫ l,mon [2,2,n] l*a l ∂simplex 2 1)=_
  simp only [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [simplex_ae 2 1] with t ht
  rcases t with _|⟨x,_|⟨y,_|⟨z,l⟩⟩⟩
  · simp at ht
  · simp at ht
  · simp at ht
  · simp only [mon,term,List.getD_cons_zero,List.getD_cons_succ,List.tail_cons]
    norm_num [Nat.factorial]
    have hfact : (n+6).factorial=(n+6)*(n+5)*(n+4)*(n+3)*(n+2)*(n+1)*n.factorial := by
      simp only [show n+6=(n+5)+1 by omega, Nat.factorial_succ]
      ring_nf
    have hf : (n.factorial:ℝ)≠0 := by positivity
    push_cast
    unfold slabNorm91
    field_simp [hf]
    ring

theorem density_general_22n91 {a : Parts→ℝ} (ha : AllTests a) (hs : SymmetricTest a)
    (M : ℝ) {δ : ℝ} (hδ : 0≤δ) (n : ℕ) (hn : 2≤n)
    (hS : ∀ (k i : ℕ), i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (error (error (signed M a))) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i≤k → k+1≤n+5 → ∀ᵐ t ∂simplex k 1, |defect i (side (error (signed M a))) t|≤δ)
    (h0 : a [1]=0) :
    |integralMom a [2,2,n]|≤2*((n:ℝ)+7)^3*δ*
      (phi91 2 (5/3) (1/3+4*Real.log ((n:ℝ)+7))+
       phi91 1 (29/20+depthMean n) (1/3+4*Real.log ((n:ℝ)+7))) := by
  have h := third_general_22n (signed_all ha M) (signed_sym hs M) hδ n hn hS hD
  have h' := odd_moment ha M (w:=[2,2,n]) (by simp) (by simpa using (by decide : Odd 3))
  rw [h0,sub_zero] at h'
  rw [h']
  exact h

#print axioms normalized_slab91
#print axioms density_general_22n91
end
end EHReflect.Moments
