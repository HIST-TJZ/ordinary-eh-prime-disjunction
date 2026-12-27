import EHReflect.K91MixedSemigroup
import EHReflect.K91GammaAbs
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter NormedSpace
open scoped Topology
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

def kernelOp (U : A) (t : ℝ) (k : ℝ→ℝ) : A :=
  ∫ s in Ioi 0, k s • NormedSpace.exp ℝ (s • (t • (U-1)))

theorem kernelOp_integrable (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) :
    IntegrableOn (fun s=>k s • NormedSpace.exp ℝ (s • (t • (U-1)))) (Ioi 0) := by
  apply hk.norm.mono' (hk.aestronglyMeasurable.smul ((exp_continuous.comp (continuous_id.smul continuous_const)).aestronglyMeasurable))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖k s • NormedSpace.exp ℝ (s • (t • (U-1)))‖≤‖k s‖
  rw [norm_smul,Real.norm_eq_abs,smul_smul]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs.le ht))

theorem kernelOp_bound (U : A) (hU : ‖U‖≤1) {t : ℝ} (ht : 0≤t)
    {k : ℝ→ℝ} (hk : IntegrableOn k (Ioi 0)) :
    ‖kernelOp U t k‖≤∫ s in Ioi 0, |k s| := by
  unfold kernelOp
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_ae (kernelOp_integrable U hU ht hk).norm hk.abs
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [norm_smul,Real.norm_eq_abs,smul_smul]
  exact mul_le_of_le_one_right (abs_nonneg _) (exp_markov_contraction U hU (s*t) (mul_nonneg hs.le ht))


#print axioms kernelOp_bound
end EHReflect.K91Mixed
