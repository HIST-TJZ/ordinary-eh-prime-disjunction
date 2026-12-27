import EHReflect.CrossRect
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Fubini with only an interior bound. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem tri_inside {s C : ℝ} {g : ℝ → ℝ → ℝ} (hs : 0 ≤ s)
    (hg : Measurable (Function.uncurry g))
    (hh : ∀ x ∈ Icc (0:ℝ) s, ∀ y ∈ Icc (0:ℝ) (s-x), |g x y| ≤ C) :
    IntervalIntegrable (fun x => ∫ y in (0:ℝ)..s-x, g x y) volume 0 s ∧
    IntervalIntegrable (fun y => ∫ x in (0:ℝ)..s-y, g x y) volume 0 s ∧
    (∫ x in (0:ℝ)..s, ∫ y in (0:ℝ)..s-x, g x y) =
    ∫ y in (0:ℝ)..s, ∫ x in (0:ℝ)..s-y, g x y := by
  let G := fun x y => if x+y ≤ s then g x y else 0
  have hi : BoxIntegrable s G := by
    apply rect_int (C:=C)
    · exact Measurable.ite (measurableSet_le (measurable_fst.add measurable_snd) measurable_const)
        hg measurable_const
    intro x hx y hy
    unfold G
    split
    · next h => exact hh _ hx _ ⟨hy.1,by linarith⟩
    · rw [abs_zero]
      exact (abs_nonneg _).trans (hh 0 ⟨le_rfl,hs⟩ 0 ⟨le_rfl,by linarith⟩)
  have h₁ (x : ℝ) (hx : x ∈ Icc 0 s) :
      (∫ y in (0:ℝ)..s-x, G x y) = ∫ y in (0:ℝ)..s-x, g x y := by
    apply intervalIntegral.integral_congr
    intro y hy
    rw [uIcc_of_le (sub_nonneg.mpr hx.2)] at hy
    exact if_pos (by linarith [hy.2] : x+y ≤ s)
  have h₂ (y : ℝ) (hy : y ∈ Icc 0 s) :
      (∫ x in (0:ℝ)..s-y, G x y) = ∫ x in (0:ℝ)..s-y, g x y := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (sub_nonneg.mpr hy.2)] at hx
    exact if_pos (by linarith [hx.2] : x+y ≤ s)
  obtain ⟨hu,hv,he⟩ := tri_down hs hi
  simp only [intervalIntegrable_iff_integrableOn_Icc_of_le hs] at hu hv ⊢
  refine ⟨hu.congr_fun h₁ measurableSet_Icc,hv.congr_fun h₂ measurableSet_Icc,?_⟩
  rw [← int_Icc hs,← int_Icc hs,← setIntegral_congr_fun measurableSet_Icc h₁,
    ← setIntegral_congr_fun measurableSet_Icc h₂,int_Icc hs,int_Icc hs,he]

theorem reflect_ae {P : ℝ → Prop} {s : ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioo 0 s), P x) :
    ∀ᵐ t ∂volume.restrict (Ioc 0 s), P (s-t) := by
  rw [← restrict_Ioo_eq_restrict_Ioc,ae_restrict_iff' measurableSet_Ioo]
  rw [ae_restrict_iff' measurableSet_Ioo] at h
  have he := (Measure.measurePreserving_sub_left (volume : Measure ℝ) s).quasiMeasurePreserving.ae h
  filter_upwards [he] with t ht hx
  exact ht ⟨sub_pos.mpr hx.2,by linarith [hx.1]⟩

theorem reflect_interval {g : ℝ → ℝ} {s : ℝ} (h : IntervalIntegrable g volume 0 s) :
    IntervalIntegrable (fun t => g (s-t)) volume 0 s := by
  simpa only [sub_self,sub_zero] using (h.comp_sub_left s).symm

theorem reflect_int {g : ℝ → ℝ} {s : ℝ} :
    (∫ t in (0:ℝ)..s, g (s-t)) = ∫ t in (0:ℝ)..s, g t := by
  rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero]

#print axioms tri_inside
#print axioms reflect_ae
end EHReflect
