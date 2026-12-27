import EHReflect.HybridConv91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open Set MeasureTheory Filter Topology
open scoped ContDiff Convolution Interval

def taperP (x : ℝ) := 1-poly (q x)
def taperP1 (x : ℝ) := -30*(q x)^2*(1-q x)^2/span
def taperP2 (x : ℝ) := -60*q x*(1-q x)*(1-2*q x)/span^2
def taperP3 (x : ℝ) := -(60-360*q x+360*(q x)^2)/span^3
def rawDDD (x : ℝ) := if x∈Ioc left right then taperP3 x else 0

theorem q_bounds {x : ℝ} (hx : x∈Icc left right) : 0≤q x ∧ q x≤1 := by
  exact ⟨div_nonneg (sub_nonneg.mpr hx.1) span_pos.le,(div_le_one span_pos).mpr (by unfold span;linarith only [hx.2])⟩
theorem q_left {x : ℝ} (hx : x≤left) : q x≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) span_pos.le
theorem q_right {x : ℝ} (hx : right≤x) : 1≤q x := (one_le_div span_pos).mpr (by unfold span;linarith)
theorem raw_middle {x : ℝ} (hx : x∈Icc left right) : taperRaw x=taperP x := by
  have h := q_bounds hx
  unfold taperRaw clipU taperP
  change 1-poly (min 1 (max 0 (q x)))=1-poly (q x)
  rw [max_eq_right h.1,min_eq_right h.2]
theorem rawD_middle {x : ℝ} (hx : x∈Icc left right) : rawD x=taperP1 x := by
  have h := q_bounds hx
  unfold rawD taperP1 posPow
  rw [max_eq_right h.1,max_eq_left (sub_nonpos.mpr h.2)]
  ring
theorem rawDD_middle {x : ℝ} (hx : x∈Icc left right) : rawDD x=taperP2 x := by
  have h := q_bounds hx
  unfold rawDD taperP2 posPow
  rw [max_eq_right h.1,max_eq_left (sub_nonpos.mpr h.2)]
  ring
theorem rawD_zero_left {x : ℝ} (hx : x≤left) : rawD x=0 := by
  have h := q_left hx
  unfold rawD posPow
  rw [max_eq_left h,max_eq_left (by linarith : q x-1≤0)]
  simp
theorem rawDD_zero_left {x : ℝ} (hx : x≤left) : rawDD x=0 := by
  have h := q_left hx
  unfold rawDD posPow
  rw [max_eq_left h,max_eq_left (by linarith : q x-1≤0)]
  simp
theorem rawD_zero_right {x : ℝ} (hx : right≤x) : rawD x=0 := by
  have h := q_right hx
  unfold rawD posPow
  rw [max_eq_right (zero_le_one.trans h),max_eq_right (sub_nonneg.mpr h)]
  ring
theorem rawDD_zero_right {x : ℝ} (hx : right≤x) : rawDD x=0 := by
  have h := q_right hx
  unfold rawDD posPow
  rw [max_eq_right (zero_le_one.trans h),max_eq_right (sub_nonneg.mpr h)]
  ring

theorem P2_deriv (x : ℝ) : HasDerivAt taperP2 (taperP3 x) x := by
  have h := ((hasDerivAt_id x).sub_const left).div_const span
  convert (((h.const_mul (-60)).mul (h.const_sub 1)).mul ((h.const_mul 2).const_sub 1)).div_const (span^2) using 1 <;>
    simp [taperP2,taperP3,q,div_eq_mul_inv] <;> ring
theorem P3_cont : Continuous taperP3 := by
  have hq : Continuous q := (continuous_id.sub continuous_const).div_const _
  unfold taperP3
  exact ((continuous_const.sub (continuous_const.mul hq)).add (continuous_const.mul (hq.pow 2))).neg.div_const _

theorem rawDDD_int : Integrable rawDDD := by
  rw [show rawDDD=(Ioc left right).indicator taperP3 from by funext x;by_cases hx : x∈Ioc left right <;> simp [rawDDD,hx] ]
  exact (integrable_indicator_iff measurableSet_Ioc).mpr
    ((P3_cont.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self)

#print axioms rawDDD_int
end EHReflect.Arithmetic.Hybrid91
