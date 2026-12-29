import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.FourierTransformDeriv
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Complex
open scoped FourierTransform RealInnerProductSpace Complex ComplexConjugate
set_option maxHeartbeats 1000000

def phase (x t : ℝ) : ℂ := Complex.exp ((↑(-2*Real.pi*x*t))*Complex.I)
def phaseInv (x t : ℝ) : ℂ := Complex.exp ((↑(2*Real.pi*x*t))*Complex.I)

theorem phase_cont : Continuous (fun p : ℝ×ℝ=>phase p.1 p.2) := by unfold phase;fun_prop
theorem phase_norm (x t : ℝ) : ‖phase x t‖=1 := by simp [phase,Complex.norm_exp]
theorem phase_conj (x t : ℝ) : conj (phaseInv x t)=phase x t := by
  unfold phase phaseInv
  rw [←Complex.exp_conj]
  congr 1
  rw [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem fourier_eq (f : ℝ → ℂ) (t : ℝ) : 𝓕 f t=∫ x,phase x t*f x := by
  simp [Real.fourierIntegral_real_eq_integral_exp_smul,phase,smul_eq_mul]

theorem inverse_eq (f : ℝ → ℂ) (x : ℝ) : 𝓕⁻ f x=∫ t,phaseInv x t*f t := by
  rw [Real.fourierIntegralInv_eq_fourierIntegral_neg,fourier_eq]
  congr 1
  funext t
  unfold phase phaseInv
  congr 2
  push_cast
  ring

theorem parseval_complex {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) :
    (∫ t,𝓕 f t*conj (𝓕 f t))=∫ x,f x*conj (f x) := by
  let g := 𝓕 f
  let K := fun p : ℝ×ℝ=>phase p.2 p.1*f p.2*conj (g p.1)
  have hK : Integrable K (volume.prod volume) := by
    have hprod := hF.norm.mul_prod hf.norm
    apply hprod.mono'
    · exact ((phase_cont.comp continuous_swap).aestronglyMeasurable.mul hf.1.snd).mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hF.1.fst)
    · filter_upwards with p
      simp [K,g,phase_norm,norm_mul,mul_comm]
  calc
    _ = ∫ t,∫ x,K (t,x) := by
      apply integral_congr_ae
      filter_upwards with t
      change _=∫ x,phase x t*f x*conj (𝓕 f t)
      rw [integral_mul_const,←fourier_eq]
    _ = ∫ x,∫ t,K (t,x) := integral_integral_swap hK
    _ = ∫ x,f x*conj (𝓕⁻ g x) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [inverse_eq,←integral_conj,←integral_const_mul]
      apply integral_congr_ae
      filter_upwards with t
      simp only [K,map_mul,phase_conj]
      ring
    _ = _ := by rw [show 𝓕⁻ g=f from hc.fourier_inversion hf hF]

theorem parseval {f : ℝ → ℂ} (hc : Continuous f) (hf : Integrable f)
    (hF : Integrable (𝓕 f)) :
    (∫ t,‖𝓕 f t‖^2)=∫ x,‖f x‖^2 := by
  have h := congrArg Complex.re (parseval_complex hc hf hF)
  have h1 : Integrable (fun t=>𝓕 f t*conj (𝓕 f t)) := by
    -- F is bounded by ||f||_1
    apply (hF.norm.const_mul (∫ x,‖f x‖)).mono'
    · exact hF.1.mul (Complex.continuous_conj.comp_aestronglyMeasurable hF.1)
    · filter_upwards with t
      rw [norm_mul,norm_conj]
      have hh : ‖𝓕 f t‖≤∫ x,‖f x‖ := by
        rw [fourier_eq]
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        apply integral_congr_ae
        filter_upwards with x
        simp [norm_mul,phase_norm]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  have h2 : Integrable (fun x=>f x*conj (f x)) := by
    -- inverse transform F implies the same bound
    apply (hf.norm.const_mul (∫ t,‖𝓕 f t‖)).mono'
    · exact hf.1.mul (Complex.continuous_conj.comp_aestronglyMeasurable hf.1)
    · filter_upwards with x
      rw [norm_mul,norm_conj]
      have hh : ‖f x‖≤∫ t,‖𝓕 f t‖ := by
        calc
          ‖f x‖=‖𝓕⁻ (𝓕 f) x‖ := by rw [hc.fourier_inversion hf hF]
          _≤_ := by
            rw [inverse_eq]
            refine (norm_integral_le_integral_norm _).trans_eq ?_
            apply integral_congr_ae
            filter_upwards with t
            simp [norm_mul,phaseInv,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_right hh (norm_nonneg _)
  change RCLike.re (∫ t,𝓕 f t*conj (𝓕 f t))=RCLike.re (∫ x,f x*conj (f x)) at h
  rw [←integral_re h1,←integral_re h2] at h
  simpa [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_pow] using h

#print axioms parseval
end EHReflect.MaskFourier91
