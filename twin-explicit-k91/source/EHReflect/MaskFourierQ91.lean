import EHReflect.MaskFourierEnergy91
import EHReflect.ListContinuous
import Mathlib.MeasureTheory.Function.L2Space
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Complex Set
open scoped FourierTransform RealInnerProductSpace Complex ComplexConjugate Topology
set_option maxHeartbeats 1000000

def prodPhase (l : Parts) (t : ℝ) := (l.map (fun x=>1-phaseInv x t)).prod
theorem phaseInv_norm (x t : ℝ) : ‖phaseInv x t‖=1 := by simp [phaseInv,Complex.norm_exp]
theorem phaseInv_add (x y t : ℝ) : phaseInv (x+y) t=phaseInv x t*phaseInv y t := by
  unfold phaseInv
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring
theorem phaseInv_zero (t : ℝ) : phaseInv 0 t=1 := by simp [phaseInv]
theorem prodPhase_cons (x : ℝ) (l : Parts) (t : ℝ) :
    prodPhase (x::l) t=(1-phaseInv x t)*prodPhase l t := rfl

theorem prodPhase_bound (l : Parts) (t : ℝ) : ‖prodPhase l t‖≤2^l.length := by
  induction l with
  | nil => simp [prodPhase]
  | cons x l ih =>
    rw [prodPhase_cons,norm_mul,List.length_cons,pow_succ']
    have he : ‖1-phaseInv x t‖≤2 := by
      calc
        _≤‖(1:ℂ)‖+‖phaseInv x t‖:=norm_sub_le _ _
        _=2:=by rw [norm_one,phaseInv_norm];norm_num
    exact mul_le_mul he ih (norm_nonneg _) (by norm_num)

theorem prodPhase_cont : Continuous (fun p : Parts×ℝ=>prodPhase p.1 p.2) := by
  apply parts_cont_chart continuous_fst (fun p l=>prodPhase l p.2)
  intro a ha
  induction a with
  | nil => exact continuous_const
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,prodPhase_cons]
    apply Continuous.mul _ (ih ha.2)
    have hg : Continuous g := ha.1
    unfold phaseInv
    fun_prop

theorem prodPhase_integrable {g : ℝ→ℂ} (hg : Integrable g) (l : Parts) (x : ℝ) :
    Integrable (fun t=>g t*phaseInv x t*prodPhase l t) := by
  have h := hg.norm.mul_const (2^l.length:ℝ)
  apply h.mono'
  · exact (hg.1.mul ((show Continuous (phaseInv x) from by unfold phaseInv;fun_prop).aestronglyMeasurable)).mul
      ((prodPhase_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards with t
    simp only [norm_mul,phaseInv_norm,mul_one]
    exact mul_le_mul_of_nonneg_left (prodPhase_bound l t) (norm_nonneg _)

theorem diff_fourier {H : ℝ→ℝ} (hc : Continuous (fun x=>(H x:ℂ))) (hH : Integrable (fun x=>(H x:ℂ)))
    (hF : Integrable (𝓕 (fun x=>(H x:ℂ)))) (l : Parts) (x : ℝ) :
    (diff l H x:ℂ)=∫ t,𝓕 (fun x=>(H x:ℂ)) t*phaseInv x t*prodPhase l t := by
  induction l generalizing x with
  | nil =>
    have h := congrFun (hc.fourier_inversion hH hF) x
    rw [inverse_eq] at h
    simp only [diff_nil,prodPhase,List.map_nil,List.prod_nil,mul_one]
    rw [←h]
    apply integral_congr_ae
    filter_upwards with t
    ring
  | cons a l ih =>
    rw [diff_cons,Complex.ofReal_sub,ih x,ih (x+a),←integral_sub (prodPhase_integrable hF l x) (prodPhase_integrable hF l (x+a))]
    apply integral_congr_ae
    filter_upwards with t
    rw [phaseInv_add,prodPhase_cons]
    ring

theorem Q_fourier {H : ℝ→ℝ} (hc : Continuous (fun x=>(H x:ℂ))) (hH : Integrable (fun x=>(H x:ℂ)))
    (hF : Integrable (𝓕 (fun x=>(H x:ℂ)))) (l : Parts) :
    (Q H l:ℂ)=∫ t,𝓕 (fun x=>(H x:ℂ)) t*prodPhase l t := by
  simpa [Q,phaseInv_zero] using diff_fourier hc hH hF l 0

theorem cs_sq {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α→ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : ∀ a,0≤f a) (hg0 : ∀ a,0≤g a)
    (hfi : Integrable (fun a=>f a^2) μ) (hgi : Integrable (fun a=>g a^2) μ) :
    (∫ a,f a*g a ∂μ)^2≤(∫ a,f a^2 ∂μ)*(∫ a,g a^2 ∂μ) := by
  have hP : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff];norm_num
  have h1 := (memLp_two_iff_integrable_sq hf).mpr hfi
  have h2 := (memLp_two_iff_integrable_sq hg).mpr hgi
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hP (Eventually.of_forall hf0) (Eventually.of_forall hg0)
      (by simpa using h1) (by simpa using h2)
  have hfn : 0≤∫ a,f a^2 ∂μ := integral_nonneg fun a=>sq_nonneg _
  have hgn : 0≤∫ a,g a^2 ∂μ := integral_nonneg fun a=>sq_nonneg _
  simp only [Real.rpow_two,Real.rpow_natCast,←Real.sqrt_eq_rpow] at h
  have hnn : 0≤∫ a,f a*g a ∂μ := integral_nonneg fun a=>mul_nonneg (hf0 a) (hg0 a)
  have hs := pow_le_pow_left₀ hnn h 2
  rw [mul_pow] at hs
  change (∫ a,f a*g a ∂μ)^2≤(Real.sqrt (∫ a,f a^2 ∂μ))^2*(Real.sqrt (∫ a,g a^2 ∂μ))^2 at hs
  exact hs.trans_eq (congrArg₂ (· * ·) (Real.sq_sqrt hfn) (Real.sq_sqrt hgn))

def W (t : ℝ) := (1+(2*Real.pi*t)^2)^3
theorem W_pos (t : ℝ) : 0<W t := by unfold W;positivity
theorem W_cont : Continuous W := by unfold W;fun_prop
theorem W_inv_int : Integrable (fun t=>1/W t) := by
  apply integrable_inv_one_add_sq.mono' (continuous_const.div W_cont (fun t=>(W_pos t).ne')).aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_eq_abs]
  change |1/W t| ≤ _
  rw [abs_of_nonneg (div_nonneg zero_le_one (W_pos t).le),←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  unfold W
  have hp : 1≤(2*Real.pi)^2 := by nlinarith [Real.pi_gt_three]
  have hh := mul_le_mul_of_nonneg_right hp (sq_nonneg t)
  rw [one_mul] at hh
  have h1 : 1+t^2≤1+(2*Real.pi*t)^2 := by nlinarith [hh]
  have h2 : 1+(2*Real.pi*t)^2≤(1+(2*Real.pi*t)^2)^3 := by
    exact le_self_pow₀ (by linarith [sq_nonneg (2*Real.pi*t)]) (by norm_num : (3:ℕ)≠0)
  exact h1.trans h2

theorem q_weighted_cs {H : ℝ→ℝ} (hc : Continuous (fun x=>(H x:ℂ))) (hH : Integrable (fun x=>(H x:ℂ)))
    (hF : Integrable (𝓕 (fun x=>(H x:ℂ)))) (hE : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    (l : Parts) :
    (Q H l)^4≤(∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)^2 *
      (∫ t,‖prodPhase l t‖^2/W t)^2 := by
  let f := fun t=>Real.sqrt (W t)*‖𝓕 (fun x=>(H x:ℂ)) t‖
  let g := fun t=>‖prodPhase l t‖/Real.sqrt (W t)
  have hf : ∀ t,0≤f t := by intro;dsimp [f];positivity
  have hg : ∀ t,0≤g t := by intro;dsimp [g];positivity
  have hfc : Continuous f := (Real.continuous_sqrt.comp W_cont).mul (fourier_cont hH).norm
  have hgc : Continuous g := (prodPhase_cont.comp (continuous_const.prodMk continuous_id)).norm.div
    (Real.continuous_sqrt.comp W_cont) (fun t=>(Real.sqrt_pos.2 (W_pos t)).ne')
  have hfe : (fun t=>(f t)^2)=(fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2) := by
    funext t;unfold f;rw [mul_pow,Real.sq_sqrt (W_pos t).le]
  have hge : (fun t=>(g t)^2)=(fun t=>‖prodPhase l t‖^2/W t) := by
    funext t;unfold g;rw [div_pow,Real.sq_sqrt (W_pos t).le]
  have hgi : Integrable (fun t=>(g t)^2) := by
    rw [hge]
    apply (W_inv_int.const_mul (((2:ℝ)^l.length)^2)).mono' (by rw [←hge];exact hgc.aestronglyMeasurable.pow 2)
    filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (W_pos t).le)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (prodPhase_bound l t) 2
    exact (div_le_div_of_nonneg_right h (W_pos t).le).trans_eq (by ring)
  have hs := cs_sq hfc.aestronglyMeasurable hgc.aestronglyMeasurable hf hg (hfe.symm ▸ hE) hgi
  have hQ := Q_fourier hc hH hF l
  have hL : |Q H l|≤∫ t,f t*g t := by
    rw [←Real.norm_eq_abs,←Complex.norm_real,hQ]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae
    filter_upwards with t
    rw [norm_mul]
    unfold f g
    field_simp [(Real.sqrt_pos.2 (W_pos t)).ne']
    ring
  have hsq := (pow_le_pow_left₀ (abs_nonneg _) hL 2).trans hs
  rw [sq_abs,hfe,hge] at hsq
  have hp := pow_le_pow_left₀ (sq_nonneg _) hsq 2
  rw [mul_pow,←pow_mul] at hp
  exact hp
#print axioms Q_fourier
#print axioms q_weighted_cs
end EHReflect.MaskFourier91
