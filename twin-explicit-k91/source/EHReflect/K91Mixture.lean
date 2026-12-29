import EHReflect.K91QuarticProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter Topology intervalIntegral
open scoped ContDiff

def rawWeight91 (lo hi x : ℝ) :=
  Real.smoothTransition (x-lo)*Real.smoothTransition (hi-x)
def massWeight91 (lo hi : ℝ) := ∫ x in lo..hi, rawWeight91 lo hi x
def mixWeight91 (lo hi x : ℝ) := rawWeight91 lo hi x /massWeight91 lo hi

theorem rawWeight_smooth91 (lo hi : ℝ) : ContDiff ℝ ∞ (rawWeight91 lo hi) := by
  exact (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

theorem rawWeight_nn91 (lo hi x : ℝ) : 0≤rawWeight91 lo hi x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

theorem rawWeight_pos91 {lo hi x : ℝ} (hl : lo<x) (hh : x<hi) : 0<rawWeight91 lo hi x := by
  unfold rawWeight91
  apply mul_pos
  · refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) ?_
    intro H
    have h := Real.smoothTransition.zero_iff_nonpos.mp H.symm
    linarith
  · refine lt_of_le_of_ne (Real.smoothTransition.nonneg _) ?_
    intro H
    have h := Real.smoothTransition.zero_iff_nonpos.mp H.symm
    linarith

theorem massWeight_pos91 {lo hi : ℝ} (hl : lo<hi) : 0<massWeight91 lo hi := by
  unfold massWeight91
  apply intervalIntegral_pos_of_pos_on ((rawWeight_smooth91 lo hi).continuous.intervalIntegrable lo hi)
  · intro x hx; exact rawWeight_pos91 hx.1 hx.2
  · exact hl

theorem mixWeight_smooth91 (lo hi : ℝ) : ContDiff ℝ ∞ (mixWeight91 lo hi) :=
  (rawWeight_smooth91 lo hi).div_const _

theorem mixWeight_nn91 {lo hi : ℝ} (hl : lo<hi) (x : ℝ) : 0≤mixWeight91 lo hi x :=
  div_nonneg (rawWeight_nn91 lo hi x) (massWeight_pos91 hl).le

theorem mixWeight_zero_left91 {lo hi x : ℝ} (hx : x≤lo) : mixWeight91 lo hi x=0 := by
  unfold mixWeight91 rawWeight91
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),zero_mul,zero_div]

theorem mixWeight_zero_right91 {lo hi x : ℝ} (hx : hi≤x) : mixWeight91 lo hi x=0 := by
  unfold mixWeight91 rawWeight91
  rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx),mul_zero,zero_div]

theorem mixWeight_mass91 {lo hi : ℝ} (hl : lo<hi) :
    ∫ x in lo..hi, mixWeight91 lo hi x = 1 := by
  unfold mixWeight91
  rw [intervalIntegral.integral_div,←massWeight91]
  exact div_self (massWeight_pos91 hl).ne'

def cumulative91 (b : ℝ) (g : ℝ→ℝ) (x : ℝ) := ∫ t in x..b, g t

theorem cumulative_deriv91 {g : ℝ→ℝ} (hg : Continuous g) (b x : ℝ) :
    HasDerivAt (cumulative91 b g) (-g x) x :=
  intervalIntegral.integral_hasDerivAt_left (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

theorem cumulative_smooth91 {g : ℝ→ℝ} (hg : ContDiff ℝ ∞ g) (b : ℝ) :
    ContDiff ℝ ∞ (cumulative91 b g) := by
  rw [contDiff_infty_iff_deriv]
  have H := cumulative_deriv91 hg.continuous b
  refine ⟨fun x=>(H x).differentiableAt,?_⟩
  rw [show deriv (cumulative91 b g) = (fun x=> -g x) from funext (fun x=>(H x).deriv)]
  exact hg.neg

theorem cumulative_zero91 {g : ℝ→ℝ} {b x : ℝ} (hx : b≤x)
    (hg : ∀ t, b≤t→g t=0) : cumulative91 b g x=0 := by
  unfold cumulative91
  rw [intervalIntegral.integral_symm]
  have h : ∫ t in b..x,g t=0 := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht=>hg t ht.1.le)
  rw [h,neg_zero]

theorem cumulative_full91 {g : ℝ→ℝ} (hg : Continuous g) {a b x : ℝ} (hx : x≤a)
    (hz : ∀ t,t≤a→g t=0) : cumulative91 b g x=cumulative91 b g a := by
  unfold cumulative91
  have h : ∫ t in x..a,g t=0 := by
    rw [intervalIntegral.integral_of_le hx]
    exact setIntegral_eq_zero_of_forall_eq_zero (fun t ht=>hz t ht.2)
  have H := intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (μ:=volume) x a) (hg.intervalIntegrable (μ:=volume) a b)
  linarith only [H,h]

#print axioms cumulative_smooth91
#print axioms mixWeight_mass91
end EHReflect
