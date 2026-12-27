import EHReflect.NaturalOrder
import Mathlib.Analysis.SpecialFunctions.Integrals

noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem cube_box (n : ℕ) : ∀ᵐ l ∂cube n, l.length = n ∧ inBox l := by
  have hm : MeasurableSet {l : Parts | inBox l} := by
    rw [measurableSet_setOf]
    apply parts_by_chart
    intro a ha
    rw [← measurableSet_setOf]
    induction a with
    | nil => simp [inBox]
    | cons g a ih =>
      rw [List.forall_mem_cons] at ha
      simp only [List.map_cons,inBox,List.forall_mem_cons]
      exact (ha.1 measurableSet_Icc).inter (ih ha.2)
  induction n with
  | zero => simp [cube,inBox]
  | succ n ih =>
    have hp : MeasurableSet {l : Parts | l.length = n+1 ∧ inBox l} :=
      (length_meas (measurableSet_singleton _)).inter hm
    rw [cube,ae_map_iff (mcons measurable_fst measurable_snd).aemeasurable hp]
    have hfst : ∀ᵐ p ∂unitMeasure.prod (cube n), p.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hsnd : ∀ᵐ p ∂unitMeasure.prod (cube n), p.2.length = n ∧ inBox p.2 :=
      Measure.quasiMeasurePreserving_snd.ae ih
    filter_upwards [hfst,hsnd] with p hx hl
    exact ⟨by simp [hl.1], hl.2.cons ⟨hx.1.le,hx.2.le⟩⟩

theorem STest.cube_integrable {n : ℕ} {f : Parts → ℝ} (hf : STest n f) :
    Integrable f (cube n) := by
  obtain ⟨B,_,hh⟩ := hf.bd
  apply (integrable_const B).mono' hf.meas.aestronglyMeasurable
  filter_upwards [cube_box n] with l hl
  rw [Real.norm_eq_abs]
  exact hh _ hl.1 hl.2

theorem STest.cube_prod {n : ℕ} {f : Parts → ℝ} (hf : STest (n+1) f) :
    Integrable (fun p : ℝ × Parts => f (p.1::p.2)) (unitMeasure.prod (cube n)) := by
  have hi := hf.cube_integrable
  rw [cube] at hi
  exact (integrable_map_measure hf.meas.aestronglyMeasurable
    (mcons measurable_fst measurable_snd).aemeasurable).mp hi

theorem STest.cube_split {n : ℕ} {f : Parts → ℝ} (hf : STest (n+1) f) :
    (∫ l, f l ∂cube (n+1)) = ∫ x, ∫ l, f (x::l) ∂cube n ∂unitMeasure := by
  rw [cube,integral_map (mcons measurable_fst measurable_snd).aemeasurable
    hf.meas.aestronglyMeasurable]
  exact integral_prod _ hf.cube_prod

theorem STest.cube_swap {n : ℕ} {f : Parts → ℝ} (hf : STest (n+1) f) :
    (∫ l, f l ∂cube (n+1)) = ∫ l, ∫ x, f (x::l) ∂unitMeasure ∂cube n := by
  rw [cube,integral_map (mcons measurable_fst measurable_snd).aemeasurable
    hf.meas.aestronglyMeasurable]
  exact integral_prod_symm _ hf.cube_prod

theorem densityAtom_test {u : ℝ} (hu : 0 < u) : OneTest (densityAtom u) := by
  have h : Measurable (densityAtom u) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_id)
      (measurable_const.div measurable_id) measurable_const
  refine ⟨h,1/u,by positivity,?_⟩
  intro x _
  have hn := density_nonneg hu [x]
  have hb := density_bound hu [x]
  simpa [density] using (abs_of_nonneg hn).trans_le hb

theorem OneTest.integrable {g : ℝ → ℝ} (hg : OneTest g) : Integrable g unitMeasure := by
  obtain ⟨B,_,hb⟩ := hg.bd
  apply (integrable_const B).mono' hg.meas.aestronglyMeasurable
  unfold unitMeasure
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact hb x ⟨hx.1.le,hx.2.le⟩

theorem densityAtom_int {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    (∫ x, densityAtom u x ∂unitMeasure) = Real.log (1/u) := by
  have he : densityAtom u = (Ioi u).indicator (fun x => 1/x) := by
    funext x
    by_cases h : u < x
    · rw [densityAtom,sieveGate,if_pos h,indicator_of_mem (show x ∈ Ioi u from h)]
    · rw [densityAtom,sieveGate,if_neg h,indicator_of_not_mem (show x ∉ Ioi u from h)]
  have hh : Ioi u ∩ Ioo 0 1 = Ioo u 1 := by
    ext x
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hu.trans h.1,h.2⟩⟩
  rw [he,integral_indicator measurableSet_Ioi,unitMeasure,
    Measure.restrict_restrict measurableSet_Ioi,hh,int_Ioo hu',integral_one_div_of_pos hu zero_lt_one]

theorem density_cube {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) (n : ℕ) :
    (∫ l, density u l ∂cube n) = Real.log (1/u)^n := by
  induction n with
  | zero => simp [cube,density]
  | succ n ih =>
    rw [(density_test hu (n+1)).cube_split]
    simp_rw [density_cons,integral_const_mul,ih]
    rw [integral_mul_const,densityAtom_int hu hu',pow_succ']

#print axioms density_cube
end EHReflect
