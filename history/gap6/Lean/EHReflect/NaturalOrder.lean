import EHReflect.WeightedMark

noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Finset

variable {n : ℕ} {u s : ℝ} {f g : Parts → ℝ}

theorem natInt_mono (hu : 0 < u) (hs : s ≤ 1)
    (hf : STest (n+1) f) (hg : STest (n+1) g)
    (he : ∀ l : Parts, l.length = n+1 → posList l → l.sum = s → f l ≤ g l) :
    natInt n u s f ≤ natInt n u s g := by
  unfold natInt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono_ae (((density_test hu _).mul hf).integrable hs)
    (((density_test hu _).mul hg).integrable hs)
  filter_upwards [simplex_ae n s] with l hl
  exact mul_le_mul_of_nonneg_left (he l hl.1 hl.2.1 hl.2.2) (density_nonneg hu _)

theorem natInt_congr
    (he : ∀ l : Parts, l.length = n+1 → posList l → l.sum = s → f l = g l) :
    natInt n u s f = natInt n u s g := by
  unfold natInt
  congr 1
  apply integral_congr_ae
  filter_upwards [simplex_ae n s] with l hl
  rw [he l hl.1 hl.2.1 hl.2.2]

theorem natInt_const_mul (a : ℝ) :
    natInt n u s (fun l => a * f l) = a * natInt n u s f := by
  have h : (fun l => density u l * (a * f l)) =
      fun l => a * (density u l * f l) := by funext l; ring
  rw [natInt,natInt,h,integral_const_mul,mul_div_assoc]

theorem natInt_add (hu : 0 < u) (hs : s ≤ 1)
    (hf : STest (n+1) f) (hg : STest (n+1) g) :
    natInt n u s (fun l => f l + g l) = natInt n u s f + natInt n u s g := by
  simp only [natInt,mul_add]
  rw [integral_add (((density_test hu _).mul hf).integrable hs)
    (((density_test hu _).mul hg).integrable hs),add_div]

def below (v t : ℝ) : ℝ := if t ≤ v then 1 else 0
def small (v : ℝ) := {l : Parts | ∃ x ∈ l, x ≤ v}

theorem below_test (v : ℝ) : OneTest (below v) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_id measurable_const)
    measurable_const measurable_const,1,zero_le_one,?_⟩
  intro t _
  unfold below
  split <;> simp

theorem small_meas (v : ℝ) : MeasurableSet (small v) := by
  unfold small
  rw [measurableSet_setOf]
  apply parts_by_chart
  intro a ha
  rw [← measurableSet_setOf]
  induction a with
  | nil => simp
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,List.mem_cons,or_and_right,exists_or,exists_eq_left]
    exact (measurableSet_le ha.1 measurable_const).union (ih ha.2)

theorem STest.indicator {k : ℕ} (hf : STest k f) {A : Set Parts} (hA : MeasurableSet A) :
    STest k (A.indicator f) := by
  obtain ⟨B,hB,h⟩ := hf.bd
  refine ⟨hf.meas.indicator hA,B,hB,?_⟩
  intro l hl hb
  by_cases ha : l ∈ A
  · rw [indicator_of_mem ha]; exact h _ hl hb
  · rw [indicator_of_not_mem ha,abs_zero]; exact hB

theorem wordSum_below (v : ℝ) (l : Parts) :
    0 ≤ wordSum (below v) l ∧ (l ∈ small v → 1 ≤ wordSum (below v) l) := by
  induction l with
  | nil => simp [wordSum,small]
  | cons t l ih =>
    have h : t::l ∈ small v ↔ t ≤ v ∨ l ∈ small v := by simp [small,List.exists_mem_cons]
    rw [wordSum_cons,h]
    unfold below at *
    by_cases ht : t ≤ v
    · rw [if_pos ht]
      exact ⟨add_nonneg zero_le_one ih.1,fun _ => le_add_of_nonneg_right ih.1⟩
    · rw [if_neg ht,zero_add]
      exact ⟨ih.1,fun hh => ih.2 (hh.resolve_left ht)⟩

theorem band_upper (hu : 0 < u) (hs : s ≤ 1) {v : ℝ}
    (hf : STest (n+1) f) (hf0 : ∀ l, 0 ≤ f l) :
    natInt n u s ((small v).indicator f) ≤
      natInt n u s (fun l => wordSum (below v) l * f l) := by
  apply natInt_mono hu hs (hf.indicator (small_meas v)) (((below_test v).sum _).mul hf)
  intro l _ _ _
  by_cases hh : l ∈ small v
  · rw [indicator_of_mem hh]
    exact le_mul_of_one_le_left (hf0 _) ((wordSum_below v _).2 hh)
  · rw [indicator_of_not_mem hh]
    exact mul_nonneg (wordSum_below _ _).1 (hf0 _)

#print axioms band_upper
end EHReflect
