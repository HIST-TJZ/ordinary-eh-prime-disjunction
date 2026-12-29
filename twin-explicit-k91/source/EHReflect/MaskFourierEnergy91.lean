import EHReflect.MaskParseval91
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Data.Real.Pi.Bounds
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Complex
open scoped FourierTransform RealInnerProductSpace Complex ComplexConjugate ContDiff
set_option maxHeartbeats 1000000

theorem fourier_cont {f : ℝ→ℂ} (hf : Integrable f) : Continuous (𝓕 f) := by
  apply VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
  · simp only [innerₗ_apply];exact continuous_inner
  · exact hf

theorem norm_bound {f : ℝ→ℂ} (t : ℝ) : ‖𝓕 f t‖≤∫ x,‖f x‖ := by
  rw [fourier_eq]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with x
  simp [norm_mul,phase_norm]

theorem norm_deriv {f : ℝ→ℂ} (hf : Integrable f) (hd : Differentiable ℝ f) (hfd : Integrable (deriv f)) (t : ℝ) :
    ‖𝓕 (deriv f) t‖=2*Real.pi*|t| *‖𝓕 f t‖ := by
  rw [Real.fourierIntegral_deriv hf hd hfd]
  simp [norm_smul,norm_mul,abs_of_pos Real.pi_pos]

theorem transform_integrable {f : ℝ→ℂ} (hf : Integrable f) (hd : Differentiable ℝ f)
    (hd1 : Differentiable ℝ (deriv f)) (hfd : Integrable (deriv f)) (hfd2 : Integrable (deriv (deriv f))) :
    Integrable (𝓕 f) := by
  let A:=∫ x,‖f x‖
  let B:=∫ x,‖deriv (deriv f) x‖
  have hA : 0≤A := integral_nonneg fun _=>norm_nonneg _
  have hB : 0≤B := integral_nonneg fun _=>norm_nonneg _
  have hi := integrable_inv_one_add_sq.const_mul (A+B)
  apply hi.mono' (fourier_cont hf).aestronglyMeasurable
  filter_upwards with t
  have h1 : ‖𝓕 f t‖≤A := norm_bound t
  have h2 : ‖𝓕 (deriv (deriv f)) t‖≤B := norm_bound t
  rw [norm_deriv hfd hd1 hfd2,norm_deriv hf hd hfd] at h2
  have hP : 1≤(2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have h3 : t^2*‖𝓕 f t‖≤B := by
    have hh:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hP (sq_nonneg t)) (norm_nonneg (𝓕 f t))
    rw [one_mul] at hh
    refine hh.trans ?_
    rw [←sq_abs t]
    nlinarith only [h2]
  change ‖𝓕 f t‖ ≤ (A+B)*(1+t^2)⁻¹
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0<1+t^2)).mpr
  nlinarith only [h1,h3]

theorem fourier_sq_int {f : ℝ→ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    Integrable (fun t=>‖𝓕 f t‖^2) := by
  apply (hF.norm.const_mul (∫ x,‖f x‖)).mono'
  · exact (hF.1.norm.mul hF.1.norm).congr (Eventually.of_forall fun _=>by simp [sq])
  · filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right (norm_bound t) (norm_nonneg _)

theorem deriv_fourier_eq {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) {j : ℕ} (hj : j≤3) :
    𝓕 (iteratedDeriv j f)=fun t=>(2*Real.pi*Complex.I*t)^j*𝓕 f t := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hdiff : Differentiable ℝ (iteratedDeriv j f) :=
      ContDiff.differentiable_iteratedDeriv j hC (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j))
    rw [iteratedDeriv_succ,Real.fourierIntegral_deriv (hI j (by omega)) hdiff
      (by rw [←iteratedDeriv_succ];exact hI (j+1) (by omega))]
    rw [ih (by omega)]
    funext t
    simp only [smul_eq_mul,pow_succ]
    ring

theorem deriv_transform_integrable {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) {j : ℕ} (hj : j≤3) :
    Integrable (𝓕 (iteratedDeriv j f)) := by
  have hd (j : ℕ) : Differentiable ℝ (iteratedDeriv j f) :=
    ContDiff.differentiable_iteratedDeriv j hC (WithTop.coe_lt_coe.mpr (ENat.coe_lt_top j))
  apply transform_integrable (hI j (by omega)) (hd j)
  · rw [←iteratedDeriv_succ];exact hd (j+1)
  · rw [←iteratedDeriv_succ];exact hI (j+1) (by omega)
  · rw [←iteratedDeriv_succ,←iteratedDeriv_succ];exact hI (j+2) (by omega)

theorem deriv_moment {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) {j : ℕ} (hj : j≤3) (t : ℝ) :
    ‖𝓕 (iteratedDeriv j f) t‖^2=(2*Real.pi*t)^(2*j)*‖𝓕 f t‖^2 := by
  rw [deriv_fourier_eq hC hI hj]
  simp [norm_mul,norm_pow,abs_of_pos Real.pi_pos]
  have he : (2*Real.pi* |t| )^2=(2*Real.pi*t)^2 := by rw [mul_pow,sq_abs];ring
  calc
    _ = ((2*Real.pi* |t| )^2)^j*‖𝓕 f t‖^2 := by rw [mul_pow,←pow_mul,Nat.mul_comm j 2,pow_mul]
    _ = _ := by rw [he,←pow_mul]

theorem moment_identity {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) {j : ℕ} (hj : j≤3) :
    (∫ t,(2*Real.pi*t)^(2*j)*‖𝓕 f t‖^2)=∫ x,‖iteratedDeriv j f x‖^2 := by
  simp_rw [←deriv_moment hC hI hj]
  exact parseval (ContDiff.continuous_iteratedDeriv j hC (WithTop.coe_le_coe.mpr (le_of_lt (ENat.coe_lt_top j)))) (hI j (by omega))
    (deriv_transform_integrable hC hI hj)

theorem weighted_energy {f : ℝ→ℂ} (hC : ContDiff ℝ ∞ f)
    (hI : ∀ j≤5,Integrable (iteratedDeriv j f)) :
    (∫ t,(1+(2*Real.pi*t)^2)^3*‖𝓕 f t‖^2)=
      (∫ x,‖f x‖^2)+3*(∫ x,‖iteratedDeriv 1 f x‖^2)+
      3*(∫ x,‖iteratedDeriv 2 f x‖^2)+(∫ x,‖iteratedDeriv 3 f x‖^2) := by
  have hi (j : ℕ) (hj : j≤3) : Integrable (fun t=>(2*Real.pi*t)^(2*j)*‖𝓕 f t‖^2) := by
    simp_rw [←deriv_moment hC hI hj]
    exact fourier_sq_int (hI j (by omega)) (deriv_transform_integrable hC hI hj)
  have he : (fun t=>(1+(2*Real.pi*t)^2)^3*‖𝓕 f t‖^2)=
      (fun t=> (2*Real.pi*t)^(2*0)*‖𝓕 f t‖^2+3*((2*Real.pi*t)^(2*1)*‖𝓕 f t‖^2)+
       3*((2*Real.pi*t)^(2*2)*‖𝓕 f t‖^2)+(2*Real.pi*t)^(2*3)*‖𝓕 f t‖^2) := by
    funext t
    ring
  have h0 := integral_add (hi 0 (by omega)) ((hi 1 (by omega)).const_mul 3)
  have h1 := integral_add ((hi 0 (by omega)).add ((hi 1 (by omega)).const_mul 3)) ((hi 2 (by omega)).const_mul 3)
  have h2 := integral_add (((hi 0 (by omega)).add ((hi 1 (by omega)).const_mul 3)).add ((hi 2 (by omega)).const_mul 3)) (hi 3 (by omega))
  simp only [Pi.add_apply] at h0 h1 h2
  rw [he,h2,h1,h0,integral_const_mul,integral_const_mul,
    moment_identity hC hI (j:=0) (by omega),moment_identity hC hI (j:=1) (by omega),
    moment_identity hC hI (j:=2) (by omega),moment_identity hC hI (j:=3) (by omega)]
  simp
#print axioms transform_integrable
#print axioms weighted_energy
end EHReflect.MaskFourier91
