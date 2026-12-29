import EHReflect.SimplexBase

/-! Fubini and slicing of the simplex, including arbitrary integrable densities. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

theorem int_Ioo {a b : ℝ} (hab : a ≤ b) (g : ℝ → ℝ) :
    (∫ x in Ioo a b, g x) = ∫ x in a..b, g x := by
  rw [← integral_Ioc_eq_integral_Ioo,intervalIntegral.integral_of_le hab]

theorem before_cons (x s : ℝ) (l : Parts) :
    x::l ∈ before s ↔ l ∈ before (s-x) := by
  simp only [before,mem_setOf_eq,List.sum_cons]
  constructor <;> intro h <;> linarith

theorem finish_cons (s x : ℝ) (l : Parts) :
    finish s (x::l) = x::finish (s-x) l := by
  simp [finish,sub_add_eq_sub_sub]

def sliceRow (s : ℝ) (f : Parts → ℝ) (p : ℝ × Parts) :=
  (before s).indicator (fun l => f (finish s l)) (p.1::p.2)

theorem sliceRow_eq (s : ℝ) (f : Parts → ℝ) (x : ℝ) :
    (fun l => sliceRow s f (x,l)) =
    (before (s-x)).indicator (fun l => f (x::finish (s-x) l)) := by
  funext l
  by_cases h : l ∈ before (s-x)
  · simp only [sliceRow,indicator_of_mem ((before_cons _ _ _).mpr h),indicator_of_mem h,finish_cons]
  · simp only [sliceRow,indicator_of_not_mem (mt (before_cons x s l).mp h),indicator_of_not_mem h]

theorem sliceRow_meas (s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    Measurable (sliceRow s f) :=
  ((hf.comp (finish_meas s)).indicator (before_meas s)).comp
    (mcons measurable_fst measurable_snd)

theorem sliceRow_integrable {n : ℕ} {s : ℝ} {f : Parts → ℝ} (hf : Measurable f)
    (hi : Integrable f (simplex (n+1) s)) :
    Integrable (sliceRow s f) (unitMeasure.prod (cube n)) := by
  have h₁ : IntegrableOn (fun l => f (finish s l)) (before s) (cube (n+1)) :=
    (integrable_map_measure hf.aestronglyMeasurable (finish_meas s).aemeasurable).mp hi
  have h₂ := (integrable_indicator_iff (before_meas s)).mpr h₁
  rw [cube] at h₂
  exact (integrable_map_measure
    (((hf.comp (finish_meas s)).indicator (before_meas s)).aestronglyMeasurable)
    (mcons measurable_fst measurable_snd).aemeasurable).mp h₂

def residual (n : ℕ) (s : ℝ) (f : Parts → ℝ) (x : ℝ) :=
  ∫ l, f (x::l) ∂simplex n (s-x)

theorem residual_eq (n : ℕ) (s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    (fun x => ∫ l, sliceRow s f (x,l) ∂cube n) = residual n s f := by
  funext x
  rw [residual,simplex_int n (s-x) (f:=fun l => f (x::l)) (hf.comp (mcons measurable_const measurable_id)),sliceRow_eq]

theorem residual_meas (n : ℕ) (s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    Measurable (residual n s f) :=
  simplex_meas n (measurable_const.sub measurable_id) (hf.comp (mcons measurable_fst measurable_snd))

theorem residual_zero (n : ℕ) {s x : ℝ} (h : s ≤ x) (f : Parts → ℝ) :
    residual n s f x = 0 := by
  rw [residual,simplex_void _ (sub_nonpos.mpr h),integral_zero_measure]

theorem simplex_split_unit {n : ℕ} {s : ℝ} {f : Parts → ℝ} (hf : Measurable f)
    (hi : Integrable f (simplex (n+1) s)) :
    IntervalIntegrable (residual n s f) volume 0 1 ∧
    (∫ l, f l ∂simplex (n+1) s) = ∫ x in (0:ℝ)..1, residual n s f x := by
  have h := sliceRow_integrable hf hi
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one,← residual_eq _ _ hf]
    exact h.integral_prod_left
  · rw [simplex_int _ _ hf, cube,integral_map (f:=(before s).indicator (fun l => f (finish s l)))
      (mcons measurable_fst measurable_snd).aemeasurable
      (((hf.comp (finish_meas s)).indicator (before_meas s)).aestronglyMeasurable)]
    change (∫ p, sliceRow s f p ∂unitMeasure.prod (cube n)) = _
    rw [integral_prod _ h,residual_eq n s hf]
    exact int_Ioo zero_le_one _

theorem simplex_split {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {f : Parts → ℝ} (hf : Measurable f) (hi : Integrable f (simplex (n+1) s)) :
    IntervalIntegrable (residual n s f) volume 0 s ∧
    (∫ l, f l ∂simplex (n+1) s) = ∫ x in (0:ℝ)..s, residual n s f x := by
  obtain ⟨hu,h⟩ := simplex_split_unit hf hi
  have h₁ : IntervalIntegrable (residual n s f) volume 0 s :=
    hu.mono_set (by rw [uIcc_of_le hs,uIcc_of_le zero_le_one]; exact Icc_subset_Icc le_rfl hs')
  have h₂ : IntervalIntegrable (residual n s f) volume s 1 :=
    hu.mono_set (by rw [uIcc_of_le hs',uIcc_of_le zero_le_one]; exact Icc_subset_Icc hs le_rfl)
  refine ⟨h₁,?_⟩
  have h₃ : (∫ x in s..(1:ℝ), residual n s f x) = 0 := by
    rw [intervalIntegral.integral_of_le hs']
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact residual_zero n hx.1.le f
  rw [h,← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,h₃,add_zero]

theorem simplex_ae_split {n : ℕ} {s : ℝ} {p : Parts → Prop}
    (hp : MeasurableSet {l | p l}) :
    (∀ᵐ l ∂simplex (n+1) s, p l) ↔ ∀ᵐ x ∂unitMeasure, ∀ᵐ l ∂simplex n (s-x), p (x::l) := by
  rw [simplex,ae_map_iff (finish_meas s).aemeasurable hp, ae_restrict_iff' (before_meas s),cube]
  have hm : MeasurableSet {l : Parts | l ∈ before s → p (finish s l)} := by
    simp only [imp_iff_not_or]
    exact (before_meas s).compl.union ((finish_meas s) hp)
  rw [ae_map_iff (mcons measurable_fst measurable_snd).aemeasurable hm,
    Measure.ae_prod_iff_ae_ae (p:=fun z : ℝ × Parts => z.1::z.2 ∈ before s → p (finish s (z.1::z.2))) ((mcons measurable_fst measurable_snd) hm)]
  apply Filter.eventually_congr
  filter_upwards with x
  rw [simplex,ae_map_iff (p:=fun l => p (x::l)) (finish_meas _).aemeasurable
    ((mcons measurable_const measurable_id) hp),ae_restrict_iff' (before_meas _)]
  simp only [before_cons,finish_cons]

#print axioms simplex_split
#print axioms simplex_ae_split
end EHReflect
