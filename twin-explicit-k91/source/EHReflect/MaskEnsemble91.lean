import EHReflect.MaskFourierQ91
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Filter Set
open scoped FourierTransform Complex
set_option maxHeartbeats 1200000

def B (t : ℝ) (l : Parts) := ‖prodPhase l t‖^2/W t
def ensemble (μ : Measure Parts) (H : ℝ→ℝ) := ∫ l,(Q H l)^4 ∂μ

theorem B_cont : Continuous (fun p : ℝ×Parts=>B p.1 p.2) :=
  ((prodPhase_cont.comp continuous_swap).norm.pow 2).div (W_cont.comp continuous_fst) (fun p=>(W_pos p.1).ne')

theorem B_nn (t : ℝ) (l : Parts) : 0≤B t l := div_nonneg (sq_nonneg _) (W_pos t).le
theorem B_bound {l : Parts} {N : ℕ} (h : l.length≤N) (t : ℝ) :
    B t l≤((2:ℝ)^N)^2/W t := by
  apply div_le_div_of_nonneg_right _ (W_pos t).le
  exact pow_le_pow_left₀ (norm_nonneg _) ((prodPhase_bound l t).trans (pow_le_pow_right₀ (by norm_num) h)) 2

theorem B_time_int (l : Parts) : Integrable (fun t=>B t l) := by
  apply (W_inv_int.const_mul (((2:ℝ)^l.length)^2)).mono'
  · exact (B_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_eq_abs,abs_of_nonneg (B_nn t l)]
    exact (B_bound (N:=l.length) le_rfl t).trans_eq (by ring)

theorem probe_int {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N) (t : ℝ) :
    Integrable (fun l=>‖prodPhase l t‖^4) μ := by
  apply (integrable_const (((2:ℝ)^N)^4)).mono'
  · exact ((prodPhase_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 4).aestronglyMeasurable
  filter_upwards [hlen] with l h
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤‖prodPhase l t‖^4)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((prodPhase_bound l t).trans (pow_le_pow_right₀ (by norm_num) h)) 4

theorem probe_cross {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N) {D : ℝ→ℝ} (hD : ∀ t,0≤D t)
    (hEt : ∀ t,(∫ l,‖prodPhase l t‖^4 ∂μ)≤(D t)^2) (t u : ℝ) :
    (∫ l,B t l*B u l ∂μ)≤(D t/W t)*(D u/W u) := by
  have hc (t : ℝ) : Continuous (fun l=>‖prodPhase l t‖^2) :=
    (prodPhase_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2
  have hi (t : ℝ) : Integrable (fun l=>(‖prodPhase l t‖^2)^2) μ := by
    simpa [←pow_mul] using probe_int hlen t
  have hs := cs_sq (hc t).aestronglyMeasurable (hc u).aestronglyMeasurable (fun _=>sq_nonneg _)
      (fun _=>sq_nonneg _) (hi t) (hi u)
  simp only [←pow_mul] at hs
  norm_num at hs
  have hpt : 0≤∫ l,‖prodPhase l t‖^4 ∂μ := integral_nonneg fun _=>by positivity
  have hpu : 0≤∫ l,‖prodPhase l u‖^4 ∂μ := integral_nonneg fun _=>by positivity
  have hh := hs.trans (mul_le_mul (hEt t) (hEt u) hpu (sq_nonneg _))
  have hco : (∫ l,‖prodPhase l t‖^2*‖prodPhase l u‖^2 ∂μ)≤D t*D u := by
    have hh' : (∫ l,‖prodPhase l t‖^2*‖prodPhase l u‖^2 ∂μ)^2≤(D t*D u)^2 := by simpa [mul_pow] using hh
    exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (mul_nonneg (hD _) (hD _)) hh'
  have he : (∫ l,B t l*B u l ∂μ)=(1/(W t*W u))*(∫ l,‖prodPhase l t‖^2*‖prodPhase l u‖^2 ∂μ) := by
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with l
    unfold B
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hco (div_nonneg zero_le_one (mul_pos (W_pos t) (W_pos u)).le)).trans_eq (by ring)

def crossK (p : (ℝ×ℝ)×Parts) := B p.1.1 p.2*B p.1.2 p.2
theorem measurable_cross_generic {T L : Type*} [MeasurableSpace T] [MeasurableSpace L]
    {b : T×L→ℝ} (hb : Measurable b) :
    Measurable (fun p : (T×T)×L => b (p.1.1,p.2)*b (p.1.2,p.2)) := by
  have h1 : Measurable (fun p : (T×T)×L => (p.1.1,p.2)) := measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable (fun p : (T×T)×L => (p.1.2,p.2)) := measurable_fst.snd.prodMk measurable_snd
  exact (hb.comp h1).mul (hb.comp h2)

set_option maxHeartbeats 100000 in
theorem crossK_meas : Measurable crossK := by
  exact measurable_cross_generic (T:=ℝ) (L:=Parts) B_cont.measurable
theorem crossK_int {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N) :
    Integrable crossK ((volume.prod volume).prod μ) := by
  have hprod := ((W_inv_int.mul_prod W_inv_int).const_mul (((2:ℝ)^N)^4)).mul_prod
    (integrable_const (μ:=μ) (1:ℝ))
  apply hprod.mono' crossK_meas.aestronglyMeasurable
  have hlen' : ∀ᵐ p : (ℝ×ℝ)×Parts ∂(volume.prod volume).prod μ,p.2.length≤N := Measure.quasiMeasurePreserving_snd.ae hlen
  filter_upwards [hlen'] with p hp
  rw [crossK,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (B_nn _ _) (B_nn _ _))]
  refine (mul_le_mul (B_bound hp _) (B_bound hp _) (B_nn _ _) (div_nonneg (sq_nonneg _) (W_pos _).le)).trans_eq ?_
  ring

theorem ensemble_inner {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N) {D : ℝ→ℝ} (hD : ∀ t,0≤D t)
    (hEt : ∀ t,(∫ l,‖prodPhase l t‖^4 ∂μ)≤(D t)^2) (hDi : Integrable (fun t=>D t/W t)) :
    (∫ l,(∫ t,B t l)^2 ∂μ)≤(∫ t,D t/W t)^2 := by
  have hK := crossK_int hlen
  have he (l : Parts) : (∫ t,B t l)^2=∫ p,crossK (p,l) ∂volume.prod volume := by
    simpa [crossK,sq] using (integral_prod_mul (fun t=>B t l) (fun t=>B t l)).symm
  simp_rw [he]
  rw [integral_integral_swap (f:=fun p l=>crossK (p,l)) hK |>.symm]
  have hDom := hDi.mul_prod hDi
  refine (integral_mono_ae hK.integral_prod_left hDom (Eventually.of_forall fun p=>probe_cross hlen hD hEt p.1 p.2)).trans_eq ?_
  simpa [sq] using (integral_prod_mul (fun t=>D t/W t) (fun t=>D t/W t))

theorem ensemble_bound {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N)
    {H : ℝ→ℝ} (hc : Continuous (fun x=>(H x:ℂ))) (hH : Integrable (fun x=>(H x:ℂ)))
    (hF : Integrable (𝓕 (fun x=>(H x:ℂ)))) (hE : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    {D : ℝ→ℝ} (hD : ∀ t,0≤D t) (hEt : ∀ t,(∫ l,‖prodPhase l t‖^4 ∂μ)≤(D t)^2)
    (hDi : Integrable (fun t=>D t/W t)) :
    ensemble μ H≤(∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)^2*(∫ t,D t/W t)^2 := by
  have hi : Integrable (fun l=>(∫ t,B t l)^2) μ := by
    have hK := crossK_int hlen
    convert hK.integral_prod_right using 1
    funext l
    simpa [crossK,sq] using (integral_prod_mul (fun t=>B t l) (fun t=>B t l)).symm
  let E := ∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2
  have hp := q_weighted_cs hc hH hF hE
  have hP (l : Parts) : (Q H l)^4≤E^2*(∫ t,B t l)^2 := hp l
  have hc' : Continuous H := by
    convert Complex.continuous_re.comp hc using 1
  have hQ : Integrable (fun l=>(Q H l)^4) μ := by
    apply (hi.const_mul (E^2)).mono' ((Q_cont hc').pow 4).aestronglyMeasurable
    filter_upwards with l
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0≤(Q H l)^4)]
    exact hP l
  unfold ensemble
  refine (integral_mono hQ (hi.const_mul _) hP).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ensemble_inner hlen hD hEt hDi) (sq_nonneg _)
#print axioms ensemble_bound
end EHReflect.MaskFourier91
