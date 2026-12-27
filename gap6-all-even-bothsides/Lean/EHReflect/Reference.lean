import EHReflect.BandProjection
import EHReflect.Cutoff
import EHReflect.RoughCompact
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Realize the natural factor-list reference functional as a finite
Borel measure, with strict lower cutoffs on every part. -/
noncomputable section
namespace EHReflect.Limit
open Filter MeasureTheory Set Four
open scoped ENNReal

def tilt {X : Type*} [MeasurableSpace X] (μ : Measure X) (w : X → ℝ) :=
  μ.withDensity fun x => ENNReal.ofReal (w x)

section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {w f : X → ℝ}

theorem tilt_integrable (hw : Measurable w) (hp : ∀ x, 0 ≤ w x) :
    Integrable f (tilt μ w) ↔ Integrable (fun x => w x * f x) μ := by
  rw [tilt,integrable_withDensity_iff_integrable_smul' hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

theorem integral_tilt (hw : Measurable w) (hp : ∀ x, 0 ≤ w x) (f : X → ℝ) :
    (∫ x, f x ∂tilt μ w) = ∫ x, w x * f x ∂μ := by
  rw [tilt,integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) f]
  simp only [ENNReal.toReal_ofReal (hp _), smul_eq_mul]

end

def coeff (P : ℝ) (n : ℕ) := P * rankFactor n / ((n+1).factorial:ℝ)
def refRow (P u : ℝ) (n : ℕ) :=
  tilt (simplex n 1) fun l => coeff P n * density u l
def reference (m : ℕ) (P u : ℝ) := ∑ n ∈ Finset.range m, refRow P u n

variable {P u : ℝ} {n m : ℕ} {f : Parts → ℝ}

theorem coeff_nonneg (hP : 0 ≤ P) (n : ℕ) : 0 ≤ coeff P n := by
  unfold coeff rankFactor
  positivity

theorem refRow_integrable (hP : 0 ≤ P) (hu : 0 < u) (hf : STest (n+1) f) :
    Integrable f (refRow P u n) := by
  apply (tilt_integrable (measurable_const.mul (density_meas _))
    (fun l => mul_nonneg (coeff_nonneg hP n) (density_nonneg hu l))).mpr
  simp only [mul_assoc]
  exact (((density_test hu _).mul hf).integrable le_rfl).const_mul _

theorem refRow_eval (hP : 0 ≤ P) (hu : 0 < u) (n : ℕ) (f : Parts → ℝ) :
    (∫ l, f l ∂refRow P u n) = P*(rankFactor n * natInt n u 1 f) := by
  rw [refRow,integral_tilt (measurable_const.mul (density_meas _))
    (fun l => mul_nonneg (coeff_nonneg hP n) (density_nonneg hu l))]
  simp only [mul_assoc,integral_const_mul]
  unfold coeff natInt
  ring

theorem ref_integrable (hP : 0 ≤ P) (hu : 0 < u) (m : ℕ) (hf : ∀ k, STest k f) :
    Integrable f (reference m P u) :=
  integrable_finset_sum_measure.mpr fun _ _ => refRow_integrable hP hu (hf _)

theorem ref_finite (hP : 0 ≤ P) (hu : 0 < u) (m : ℕ) : IsFiniteMeasure (reference m P u) :=
  (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ) ≠ 0)).mp
    (ref_integrable hP hu m fun k => STest.const k 1)

theorem ref_eval (hP : 0 ≤ P) (hu : 0 < u) (m : ℕ) (hf : ∀ k, STest k f) :
    (∫ l, f l ∂reference m P u) = P * rankTotal m u 1 rankFactor f := by
  rw [reference, integral_finset_sum_measure (fun _ _ => refRow_integrable hP hu (hf _)),
    rankTotal,Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => refRow_eval hP hu n _

theorem ref_strip (hP : 0 ≤ P) (hu : 0 < u) {j : ℕ} (huj : u ≤ low j)
    (m : ℕ) (hf : ∀ k, STest k f) :
    (∫ l, (strip j).indicator f l ∂reference m P u) =
      P * bandTotal m (low j) (dy j) 1 rankFactor f := by
  rw [ref_eval hP hu m (fun k => (hf k).indicator (strip_meas j)),bandTotal,rankTotal,rankTotal]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  unfold natInt
  congr 2
  apply integral_congr_ae
  filter_upwards with l
  by_cases hx : l ∈ small (low j)
  · rw [indicator_of_not_mem (show l ∉ strip j from fun h => h.2 hx),density_exclude hx,
      zero_mul,mul_zero]
  · rw [density_no_small huj hx]
    by_cases hh : l ∈ small (dy j)
    · rw [indicator_of_mem (show l ∈ strip j from ⟨hh,hx⟩),indicator_of_mem hh]
    · rw [indicator_of_not_mem (show l ∉ strip j from fun h => hh h.1),indicator_of_not_mem hh]

#print axioms ref_finite
#print axioms ref_strip
end EHReflect.Limit
