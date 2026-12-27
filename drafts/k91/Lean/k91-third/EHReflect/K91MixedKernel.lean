import EHReflect.K91MixedKernelBase
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 2000000
variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem kernelOp_ibp (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k k' : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) (hk' : IntegrableOn k' (Ioi 0))
    (hd : ∀ x, HasDerivAt k (k' x) x) (hl : Tendsto k atTop (𝓝 0)) :
    (t • (U-1))*kernelOp U t k = -(k 0 • (1:A))-kernelOp U t k' := by
  let D := t • (U-1)
  let S := fun s : ℝ => NormedSpace.exp ℝ (s • D)
  have hD : ∀ s, HasDerivAt S (D*S s) s := fun s=>hasDerivAt_exp_smul_const' D s
  have hder : ∀ s, HasDerivAt (fun s=>k s • S s) (k' s • S s + D*(k s • S s)) s := by
    intro s
    convert (hd s).smul (hD s) using 1 <;> rw [mul_smul_comm] <;> abel
  have hI := kernelOp_integrable U hU ht hk
  have hI' := kernelOp_integrable U hU ht hk'
  change IntegrableOn (fun s=>k s • S s) (Ioi 0) at hI
  change IntegrableOn (fun s=>k' s • S s) (Ioi 0) at hI'
  have hm : IntegrableOn (fun s=>D*(k s • S s)) (Ioi 0) := hI.const_mul _
  have hlim : Tendsto (fun s=>k s • S s) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _)
      (g:=fun s=>‖k s‖)
      ?_ (by simpa using hl.norm)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
    rw [norm_smul,show s • D=(s*t) • (U-1) by simp [D,smul_smul]]
    exact mul_le_of_le_one_right (norm_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs ht))
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _=>hder x) (hI'.add hm) hlim
  rw [integral_add hI' hm,integral_const_mul_of_integrable hI,zero_sub] at h
  simp only [S,zero_smul,NormedSpace.exp_zero] at h
  change _ = -(k 0 • (1:A))- _
  change D*(∫ s in Ioi 0,k s • S s)=-(k 0 • (1:A))-(∫ s in Ioi 0,k' s • S s)
  change (∫ s in Ioi 0,k' s • S s)+D*(∫ s in Ioi 0,k s • S s)=-(k 0 • (1:A)) at h
  abel_nf at h ⊢
  exact (eq_sub_iff_add_eq.mpr (by simpa [add_comm] using h))

#print axioms kernelOp_ibp
end EHReflect.K91Mixed
