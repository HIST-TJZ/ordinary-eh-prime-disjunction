import EHReflect.FractionDensity
import EHReflect.Triangles

/-! Upper bound for signed integrals supported in a local interval. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

theorem localIntegral {f : ℝ → ℝ} {a b C s : ℝ} (hs : 0 ≤ s) (hab : a ≤ b)
    (hC : 0 ≤ C) (hf : Continuous f) (hmax : ∀ x ∈ Icc 0 s, f x ≤ C)
    (hz : ∀ x ∈ Icc 0 s, x ∉ Icc a b → f x = 0) :
    (∫ x in (0:ℝ)..s, f x) ≤ (b-a)*C := by
  have he : EqOn f ((Icc a b).indicator f) (Icc 0 s) := by
    intro x hx
    by_cases h : x ∈ Icc a b
    · exact (indicator_of_mem h f).symm
    · rw [Set.indicator_of_not_mem h,hz x hx h]
  rw [← int_Icc hs,setIntegral_congr_fun measurableSet_Icc he,
    setIntegral_indicator measurableSet_Icc]
  have hc : IsCompact (Icc 0 s ∩ Icc a b) := isCompact_Icc.inter isCompact_Icc
  refine (setIntegral_mono_on (hf.continuousOn.integrableOn_compact hc)
    (continuous_const.continuousOn.integrableOn_compact hc)
    (measurableSet_Icc.inter measurableSet_Icc) (fun x hx => hmax x hx.1)).trans ?_
  rw [setIntegral_const,smul_eq_mul]
  have hm := measureReal_mono (μ:=volume) (inter_subset_right (s:=Icc 0 s) (t:=Icc a b))
    (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  rw [Real.volume_real_Icc_of_le hab] at hm
  exact mul_le_mul_of_nonneg_right hm hC

#print axioms localIntegral
end EHReflect.Fractional
