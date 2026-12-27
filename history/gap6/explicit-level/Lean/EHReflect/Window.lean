import EHReflect.BernL1
import EHReflect.ScaleStab

/-! The weighted discrepancy of the two possible marked positions on a moving interval. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter

def edge (d : ℝ) (w : ℝ → ℝ) (x : ℝ) := w x * (if d < x then 1 else 0)
def window (d : ℝ) (w : ℝ → ℝ) (x : ℝ) := edge d w x - edge (2*d) w x
def skew (f : Parts → ℝ) (s : ℝ) (z : Parts) (x : ℝ) :=
  f (x::(s-x)::z)-f ((s-x)::x::z)
def testIntegral (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ) (w : ℝ → ℝ) :=
  ∫ x in (0:ℝ)..s, window d w x * skew f s z x

variable {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem edge_rise (d : ℝ) (h : Rise w) : Rise (edge d w) := h.mul (rise_step _)

theorem window_meas (d : ℝ) (h : Rise w) : Measurable (window d w) :=
  (edge_rise d h).meas.sub (edge_rise _ h).meas

theorem window_eq (hd : 0 ≤ d) (w : ℝ → ℝ) (x : ℝ) :
    window d w x = (Ioc d (2*d)).indicator w x := by
  by_cases h₁ : d < x
  · by_cases h₂ : 2*d < x
    · simp [window,edge,h₁,h₂,indicator_of_not_mem (show x ∉ Ioc d (2*d) from fun h => not_le.mpr h₂ h.2)]
    · simp [window,edge,h₁,h₂,indicator_of_mem (show x ∈ Ioc d (2*d) from ⟨h₁,le_of_not_gt h₂⟩)]
  · have h₂ : ¬2*d < x := by linarith
    simp [window,edge,h₁,h₂,indicator_of_not_mem (show x ∉ Ioc d (2*d) from fun h => h₁ h.1)]

theorem window_mem (hx : a ∈ Ioc d (2*d)) (w : ℝ → ℝ) : window d w a = w a := by
  simp [window,edge,hx.1,not_lt.mpr hx.2]

theorem window_out (hd : 0 ≤ d) (hx : a ∉ Ioc d (2*d)) (w : ℝ → ℝ) : window d w a = 0 := by
  rw [window_eq hd,indicator_of_not_mem hx]

theorem window_nn (hd : 0 ≤ d) (hw : Rise w) (x : ℝ) : 0 ≤ window d w x := by
  by_cases h : x ∈ Ioc d (2*d)
  · rw [window_mem h]; exact hw.nn _
  · rw [window_out hd h]

theorem window_le (hd : 0 ≤ d) (hw : Rise w) (x : ℝ) : window d w x ≤ 1 := by
  by_cases h : x ∈ Ioc d (2*d)
  · rw [window_mem h]; exact hw.le _
  · rw [window_out hd h]; exact zero_le_one

theorem window_int (d : ℝ) (hw : Rise w) (p q : ℝ) :
    IntervalIntegrable (window d w) volume p q :=
  (edge_rise d hw).mono.intervalIntegrable.sub (edge_rise _ hw).mono.intervalIntegrable

theorem window_mass (hd : 0 ≤ d) (hs : 2*d ≤ s) (hw : Rise w) :
    (∫ x in (0:ℝ)..s, window d w x) ≤ d := by
  simp only [window_eq hd]
  rw [intervalIntegral.integral_of_le (by linarith : 0 ≤ s),integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset (Ioc_subset_Ioc hd hs),← intervalIntegral.integral_of_le
      (by linarith : d ≤ 2*d)]
  have h₁ := interval_bound (by linarith : d ≤ 2*d) (C:=1) (fun x _ => hw.abs x)
  linarith only [(abs_le.mp h₁).2]

theorem skew_meas (hf : AllTests f) (s : ℝ) (z : Parts) : Measurable (skew f s z) :=
  ((hf 0).meas.comp (mcons measurable_id (mcons (measurable_const.sub measurable_id)
    measurable_const))).sub ((hf 0).meas.comp (mcons (measurable_const.sub measurable_id)
      (mcons measurable_id measurable_const)))

theorem skew_box (hf : AllTests f) (hz : inBox z) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s ≤ (1:ℝ), ∀ x ∈ Icc (0:ℝ) s, |skew f s z x| ≤ B := by
  obtain ⟨B,hB,h⟩ := (hf (z.length+2)).bd
  refine ⟨B+B,by positivity,?_⟩
  intro s hs x hx
  have hy : s-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,(sub_le_self _ hx.1).trans hs⟩
  have ht : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hs⟩
  exact (abs_sub _ _).trans
    (add_le_add (h _ rfl ((hz.cons hy).cons ht)) (h _ rfl ((hz.cons ht).cons hy)))

theorem test_int (hf : AllTests f) (hz : inBox z) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hd : 0 ≤ d) (hw : Rise w) :
    IntervalIntegrable (fun x => window d w x * skew f s z x) volume 0 s := by
  obtain ⟨B,hB,h⟩ := skew_box hf hz
  apply interval_bd (C:=B) ((window_meas d hw).mul (skew_meas hf _ _)) _ hs
  intro x hx
  rw [abs_mul,abs_of_nonneg (window_nn hd hw _)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window_le hd hw _)).trans (h _ hs' x hx)

theorem Strong.skew_bd (h : Strong f b C s z) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 s), |skew f s z x| ≤ 2*C := by
  have h₁ := simplex_pair_ae h.le (h.bounded 1)
  have h₂ := simplex_pair_ae h.le (ae_bring (le_refl 1) h.pos.le h.le (h.bounded 1))
  filter_upwards [h₁,h₂] with x hx hy
  exact (abs_sub _ _).trans ((add_le_add hx hy).trans_eq (by ring))

#print axioms window_mass
end EHReflect.Moments
