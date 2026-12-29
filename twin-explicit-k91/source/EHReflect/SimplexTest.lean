import EHReflect.SimplexSplit

/-! Bounded tests on one fixed rank. The bound concerns the closed unit cube,
while the actual simplex measure lives on positive coordinates. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set

def inBox (l : Parts) := ∀ x ∈ l, x ∈ Icc (0:ℝ) 1

theorem inBox.cons {x : ℝ} {l : Parts} (h : inBox l) (hx : x ∈ Icc (0:ℝ) 1) :
    inBox (x::l) := List.forall_mem_cons.mpr ⟨hx,h⟩

theorem inBox.coord {l : Parts} (h : inBox l) (i : ℕ) : l.getD i 0 ∈ Icc (0:ℝ) 1 := by
  rw [List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi]
    exact h _ (List.getElem_mem hi)
  · rw [List.getElem?_eq_none (by omega)]
    exact ⟨le_rfl,zero_le_one⟩

theorem simplex_box (n : ℕ) {s : ℝ} (hs : s ≤ 1) :
    ∀ᵐ l ∂simplex n s, l.length = n+1 ∧ inBox l := by
  filter_upwards [simplex_ae n s] with l hl
  refine ⟨hl.1, fun x hx => ⟨(hl.2.1 x hx).le,?_⟩⟩
  exact (List.single_le_sum (fun y hy => (hl.2.1 y hy).le) x hx).trans (hl.2.2.trans_le hs)

instance unit_prob : IsProbabilityMeasure unitMeasure := by
  constructor
  rw [unitMeasure,Measure.restrict_apply_univ,Real.volume_Ioo,sub_zero,ENNReal.ofReal_one]

instance cube_prob (n : ℕ) : IsProbabilityMeasure (cube n) := by
  induction n with
  | zero => rw [cube]; infer_instance
  | succ n ih =>
    constructor
    rw [cube,Measure.map_apply (mcons measurable_fst measurable_snd) MeasurableSet.univ,
      preimage_univ,measure_univ]

theorem simplex_mass_le (n : ℕ) (s : ℝ) : (simplex n s).real univ ≤ 1 := by
  rw [measureReal_def,simplex,Measure.map_apply (finish_meas s) MeasurableSet.univ,
    preimage_univ,Measure.restrict_apply_univ]
  exact measureReal_le_one

structure STest (k : ℕ) (f : Parts → ℝ) : Prop where
  meas : Measurable f
  bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ l : Parts, l.length = k → inBox l → |f l| ≤ B

namespace STest
variable {k n : ℕ} {f g : Parts → ℝ} {s : ℝ}

theorem const (k : ℕ) (c : ℝ) : STest k (fun _ => c) :=
  ⟨measurable_const,|c|,abs_nonneg _,fun _ _ _ => le_rfl⟩

theorem coord (k i : ℕ) : STest k (fun l => l.getD i 0) := by
  refine ⟨coord_meas i,1,zero_le_one,?_⟩
  intro l _ hl
  rw [abs_of_nonneg (hl.coord i).1]
  exact (hl.coord i).2

theorem cons (hf : STest (k+1) f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    STest k (fun l => f (x::l)) := by
  obtain ⟨B,hB,hh⟩ := hf.bd
  exact ⟨hf.meas.comp (mcons measurable_const measurable_id),B,hB,
    fun l hl hb => hh _ (by simp [hl]) (hb.cons hx)⟩

theorem mul (hf : STest k f) (hg : STest k g) : STest k (fun l => f l * g l) := by
  obtain ⟨A,hA,h₁⟩ := hf.bd
  obtain ⟨B,hB,h₂⟩ := hg.bd
  refine ⟨hf.meas.mul hg.meas,A*B,mul_nonneg hA hB,?_⟩
  intro l hl hb
  rw [abs_mul]
  exact mul_le_mul (h₁ _ hl hb) (h₂ _ hl hb) (abs_nonneg _) hA

theorem add (hf : STest k f) (hg : STest k g) : STest k (fun l => f l + g l) := by
  obtain ⟨A,hA,h₁⟩ := hf.bd
  obtain ⟨B,hB,h₂⟩ := hg.bd
  refine ⟨hf.meas.add hg.meas,A+B,add_nonneg hA hB,?_⟩
  intro l hl hb
  exact (abs_add_le _ _).trans (add_le_add (h₁ _ hl hb) (h₂ _ hl hb))

theorem sub (hf : STest k f) (hg : STest k g) : STest k (fun l => f l - g l) := by
  simpa only [sub_eq_add_neg, neg_one_mul] using hf.add ((const k (-1)).mul hg)

theorem pow (hf : STest k f) (j : ℕ) : STest k (fun l => (f l)^j) := by
  induction j with
  | zero => simpa using const k 1
  | succ i ih => simpa only [pow_succ] using ih.mul hf

theorem integrable (hf : STest (n+1) f) (hs : s ≤ 1) : Integrable f (simplex n s) := by
  obtain ⟨B,hB,hh⟩ := hf.bd
  apply (integrable_const B).mono' hf.meas.aestronglyMeasurable
  filter_upwards [simplex_box n hs] with l hl
  rw [Real.norm_eq_abs]
  exact hh _ hl.1 hl.2

theorem int_bound {B : ℝ} (hB : 0 ≤ B)
    (hh : ∀ l : Parts, l.length = n+1 → inBox l → |f l| ≤ B) (hs : s ≤ 1) :
    ‖∫ l, f l ∂simplex n s‖ ≤ B := by
  refine (norm_integral_le_of_norm_le_const (C:=B) ?_).trans
    (mul_le_of_le_one_right hB (simplex_mass_le _ _))
  filter_upwards [simplex_box n hs] with l hl
  rw [Real.norm_eq_abs]
  exact hh _ hl.1 hl.2

theorem split (hf : STest (n+2) f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (∫ l, f l ∂simplex (n+1) s) = ∫ x in (0:ℝ)..s, residual n s f x :=
  (simplex_split hs hs' hf.meas (hf.integrable hs')).2

theorem split_int (hf : STest (n+2) f) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    IntervalIntegrable (residual n s f) volume 0 s :=
  (simplex_split hs hs' hf.meas (hf.integrable hs')).1

end STest
#print axioms STest.split
end EHReflect
