import EHReflect.MaskHsmallCases91
import EHReflect.Eliminate
import EHReflect.OrderedColumn

-- Source block MaskAllSmall91 (draft split retained separately)
noncomputable section
namespace EHReflect.MaskFourier91
open MeasureTheory Set Filter Finset
open scoped FourierTransform Complex
set_option maxHeartbeats 2000000

def Iprobe (l : Parts) := (∫ t,B t l)^2

theorem Iprobe_int {μ : Measure Parts} [IsFiniteMeasure μ] {N : ℕ}
    (hlen : ∀ᵐ l ∂μ,l.length≤N) : Integrable Iprobe μ := by
  have hK := crossK_int hlen
  convert hK.integral_prod_right using 1
  funext l
  simpa [Iprobe,crossK,sq] using (integral_prod_mul (fun t=>B t l) (fun t=>B t l)).symm

theorem integral_probe_meas_generic {T L : Type*} [MeasurableSpace T] [MeasurableSpace L]
    (M : Measure T) [SFinite M] {f : T×L→ℝ} (hf : Measurable f) :
    Measurable (fun l=>(∫ t,f (t,l) ∂M)^2) :=
  (hf.stronglyMeasurable.integral_prod_left' (μ:=M)).measurable.pow_const _

theorem Iprobe_meas : Measurable Iprobe := integral_probe_meas_generic volume B_cont.measurable

theorem prodPhase_append_last (l : Parts) (x t : ℝ) :
    prodPhase (l++[x]) t=prodPhase l t*(1-phaseInv x t) := by simp [prodPhase]

theorem endpoint_probe_abstract {H : ℝ→ℝ} {S : ℝ}
    (hc : Continuous (fun x=>(H x:ℂ))) (hH : Integrable (fun x=>(H x:ℂ)))
    (hF : Integrable (𝓕 (fun x=>(H x:ℂ))))
    (hEi : Integrable (fun t=>W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2))
    (hEnergy : (∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2)≤S)
    (l : Parts) (x : ℝ) : (Q H (l++[x]))^4≤16*S^2*Iprobe l := by
  have hEn : 0≤∫ t,W t*‖𝓕 (fun x=>(H x:ℂ)) t‖^2 := integral_nonneg fun t=>mul_nonneg (W_pos t).le (sq_nonneg _)
  have hE := q_weighted_cs (H:=H) hc hH hF hEi (l++[x])
  have hB (t : ℝ) : B t (l++[x])≤4*B t l := by
    unfold B
    rw [prodPhase_append_last,norm_mul,mul_pow]
    have hp := pow_le_pow_left₀ (norm_nonneg _) (phase_one_norm x t) 2
    norm_num at hp
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (W_pos t).le).trans_eq (by ring)
  have ht := integral_mono (B_time_int (l++[x])) ((B_time_int l).const_mul 4) hB
  rw [integral_const_mul] at ht
  refine hE.trans ((mul_le_mul (pow_le_pow_left₀ hEn hEnergy 2)
    (pow_le_pow_left₀ (integral_nonneg fun t=>B_nn t _) ht 2) (sq_nonneg _) (sq_nonneg _)).trans_eq ?_)
  unfold Iprobe
  ring

#print axioms endpoint_probe_abstract
end EHReflect.MaskFourier91
