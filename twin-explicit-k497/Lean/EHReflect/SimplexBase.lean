import EHReflect.ListBorel
import EHReflect.Triangles

/-! Simplex Lebesgue measure, represented by the free coordinates in a unit cube.
The measure with index n has n free variables and n+1 parts, of total s ∈ (0,1]. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

def unitMeasure : Measure ℝ := volume.restrict (Ioo 0 1)
instance : IsFiniteMeasure unitMeasure := by unfold unitMeasure; infer_instance

def cube : ℕ → Measure Parts
  | 0 => Measure.dirac []
  | n+1 => (unitMeasure.prod (cube n)).map (fun p => p.1 :: p.2)

instance cube_finite (n : ℕ) : IsFiniteMeasure (cube n) := by
  induction n with
  | zero => rw [cube]; infer_instance
  | succ n ih => rw [cube]; exact Measure.isFiniteMeasure_map _ _

def finish (s : ℝ) (l : Parts) := l ++ [s-l.sum]
def before (s : ℝ) := {l : Parts | l.sum < s}
def simplex (n : ℕ) (s : ℝ) : Measure Parts :=
  ((cube n).restrict (before s)).map (finish s)

instance simplex_finite (n : ℕ) (s : ℝ) : IsFiniteMeasure (simplex n s) :=
  Measure.isFiniteMeasure_map _ _

@[fun_prop] theorem finish_m {α : Type*} [MeasurableSpace α] {s : α → ℝ} {l : α → Parts}
    (hs : Measurable s) (hl : Measurable l) :
    Measurable (fun x => finish (s x) (l x)) :=
  mappend hl (mcons (hs.sub (sum_meas.comp hl)) measurable_const)

theorem finish_meas (s : ℝ) : Measurable (finish s) := finish_m measurable_const measurable_id

theorem before_meas (s : ℝ) : MeasurableSet (before s) :=
  measurableSet_lt sum_meas measurable_const

def posList (l : Parts) := ∀ x ∈ l, 0 < x

theorem posList_meas : MeasurableSet {l : Parts | posList l} := by
  rw [measurableSet_setOf]
  apply parts_by_chart
  intro a ha
  rw [← measurableSet_setOf]
  induction a with
  | nil => simp [posList]
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,posList,List.forall_mem_cons]
    exact (measurableSet_lt measurable_const ha.1).inter (ih ha.2)

theorem cube_ae (n : ℕ) : ∀ᵐ l ∂cube n, l.length = n ∧ posList l := by
  induction n with
  | zero => simp [cube,posList]
  | succ n ih =>
    have hp : MeasurableSet {l : Parts | l.length = n+1 ∧ posList l} :=
      (length_meas (measurableSet_singleton _)).inter posList_meas
    rw [cube,ae_map_iff (mcons measurable_fst measurable_snd).aemeasurable hp]
    have hfst : ∀ᵐ p ∂unitMeasure.prod (cube n), p.1 ∈ Ioo (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    have hsnd : ∀ᵐ p ∂unitMeasure.prod (cube n), p.2.length = n ∧ posList p.2 :=
      Measure.quasiMeasurePreserving_snd.ae ih
    filter_upwards [hfst,hsnd] with p hx hl
    exact ⟨by simp [hl.1], List.forall_mem_cons.mpr ⟨hx.1,hl.2⟩⟩

theorem posList.sum_nn {l : Parts} (h : posList l) : 0 ≤ l.sum :=
  List.sum_nonneg fun x hx => (h x hx).le

theorem simplex_ae (n : ℕ) (s : ℝ) :
    ∀ᵐ l ∂simplex n s, l.length = n+1 ∧ posList l ∧ l.sum = s := by
  have hp : MeasurableSet {l : Parts | l.length = n+1 ∧ posList l ∧ l.sum = s} :=
    (length_meas (measurableSet_singleton _)).inter
      (posList_meas.inter (sum_meas (measurableSet_singleton s)))
  rw [simplex,ae_map_iff (finish_meas s).aemeasurable hp,ae_restrict_iff' (before_meas s)]
  filter_upwards [cube_ae n] with l hl hx
  change l.sum < s at hx
  refine ⟨by simp [finish,hl.1],?_,by simp [finish]⟩
  intro x h
  rcases List.mem_append.mp h with hm|hm
  · exact hl.2 x hm
  · have : x = s-l.sum := List.mem_singleton.mp hm
    rw [this]
    exact sub_pos.mpr hx

theorem simplex_int (n : ℕ) (s : ℝ) {f : Parts → ℝ} (hf : Measurable f) :
    (∫ l, f l ∂simplex n s) =
    ∫ l, (before s).indicator (fun l => f (finish s l)) l ∂cube n := by
  rw [simplex,integral_map (finish_meas s).aemeasurable hf.aestronglyMeasurable,
    integral_indicator (before_meas s)]

theorem simplex_meas {α : Type*} [MeasurableSpace α] (n : ℕ)
    {s : α → ℝ} {f : α → Parts → ℝ} (hs : Measurable s)
    (hf : Measurable (Function.uncurry f)) :
    Measurable (fun x => ∫ l, f x l ∂simplex n (s x)) := by
  have he (x : α) := simplex_int n (s x)
    (f:=f x) (hf.comp (measurable_const.prodMk measurable_id))
  simp_rw [he]
  let P : Set (α × Parts) := {p | p.2.sum < s p.1}
  have hp : MeasurableSet P := measurableSet_lt (sum_meas.comp measurable_snd) (hs.comp measurable_fst)
  have hh : Measurable (P.indicator (fun p : α × Parts => f p.1 (finish (s p.1) p.2))) :=
    (hf.comp (measurable_fst.prodMk (finish_m (hs.comp measurable_fst) measurable_snd))).indicator hp
  exact (hh.stronglyMeasurable.integral_prod_right' (ν:=cube n)).measurable

theorem simplex_atom {s : ℝ} (hs : 0 < s) : simplex 0 s = Measure.dirac [s] := by
  have h : ([]:Parts) ∈ before s := by simpa [before] using hs
  classical
  rw [simplex,cube,restrict_dirac,if_pos h,Measure.map_dirac (finish_meas s)]
  simp [finish]

theorem simplex_void (n : ℕ) {s : ℝ} (hs : s ≤ 0) : simplex n s = 0 := by
  have hh : (cube n) (before s) = 0 := by
    rw [← compl_mem_ae_iff]
    filter_upwards [cube_ae n] with l hl
    exact not_lt.mpr (hs.trans hl.2.sum_nn)
  rw [simplex,Measure.restrict_eq_zero.mpr hh,Measure.map_zero]

#print axioms simplex_ae
#print axioms simplex_meas
end EHReflect
