import EHReflect.K91GammaNorm
noncomputable section
namespace EHReflect.K91Mixed
open MeasureTheory Set Filter Finset
set_option maxHeartbeats 0

theorem gammaAbs_le {p : ℝ→ℝ} (hp : Measurable p) {K C : ℝ} (hC : 0<C)
    (hI : IntegrableOn (fun x=>Real.exp (-x)*(p x)^2) (Ioi 0))
    (hK : ∫ x in Ioi 0, Real.exp (-x)*(p x)^2=K)
    (hKC : K≤C^2) :
    IntegrableOn (fun x=>Real.exp (-x)*|p x|) (Ioi 0) ∧
      (∫ x in Ioi 0, Real.exp (-x)*|p x|)≤C := by
  have hG : IntegrableOn (fun x=>Real.exp (-x)) (Ioi 0) := by convert gammaMon_integrable 0 using 1; funext x; simp [gammaMon]
  have hG1 : ∫ x in Ioi 0, Real.exp (-x)=1 := by simpa [gammaMon] using gammaMon_integral 0
  let b := fun x : ℝ=> Real.exp (-x)*(p x)^2/(2*C)+(C/2)*Real.exp (-x)
  have hb : IntegrableOn b (Ioi 0) := (hI.div_const _).add (hG.const_mul _)
  have hpoint : ∀ x, Real.exp (-x)*|p x|≤b x := by
    intro x
    have h : |p x|≤(p x)^2/(2*C)+C/2 := by
      have he : (p x)^2/(2*C)+C/2=((p x)^2+C^2)/(2*C) := by field_simp;ring
      rw [he]
      apply (le_div_iff₀ (by positivity)).2
      nlinarith only [sq_nonneg (|p x|-C),sq_abs (p x)]
    unfold b
    have hh := mul_le_mul_of_nonneg_left h (Real.exp_nonneg (-x))
    linarith only [hh,show Real.exp (-x)*((p x)^2/(2*C)+C/2) =
      Real.exp (-x)*(p x)^2/(2*C)+C/2*Real.exp (-x) by ring]
  have ha : IntegrableOn (fun x=>Real.exp (-x)*|p x|) (Ioi 0) := by
    apply hb.mono' ((Real.measurable_exp.comp measurable_neg).mul (continuous_abs.measurable.comp hp)).aestronglyMeasurable
    filter_upwards with x
    change ‖Real.exp (-x)*|p x|‖≤b x
    rw [Real.norm_of_nonneg (show 0≤Real.exp (-x)*|p x| by positivity)]
    exact hpoint x
  refine ⟨ha,?_⟩
  have h := integral_mono_ae ha hb (ae_of_all _ hpoint)
  unfold b at h
  rw [integral_add (hI.div_const _) (hG.const_mul _),integral_div,integral_const_mul,hK,hG1,mul_one] at h
  have hh : K/(2*C)≤C/2 := (div_le_iff₀ (by positivity)).2 (by nlinarith only [hKC])
  linarith only [h,hh]

#print axioms gammaAbs_le
end EHReflect.K91Mixed
