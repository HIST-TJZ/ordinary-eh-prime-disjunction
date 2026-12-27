import EHReflect.SqrtMass224
noncomputable section
namespace EHReflect.Arithmetic.DirectMark224
open Short Finset Limit Filter Topology MeasureTheory
open scoped Interval

theorem invSqrt_integral {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    (∫ x in a..b,invSqrt a x)=2*Real.sqrt b-2*Real.sqrt a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ ((invSqrt_cont ha).intervalIntegrable _ _)
  intro x hx
  rw [Set.uIcc_of_le hab] at hx
  have hz := ha.trans_le hx.1
  have hs := Real.sqrt_pos.2 hz
  convert (Real.hasDerivAt_sqrt hz.ne').const_mul 2 using 1
  unfold invSqrt
  rw [max_eq_right hx.1]
  field_simp [hs.ne']

theorem sqrtMass_limit {L : ℕ} (he : EHAt L) {w : ℝ} (hw : 0<w) (hw' : w≤1) :
    Tendsto (fun X=>sqrtMass X w) atTop (𝓝 (2*Real.sqrt w)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a : ℝ := min (w/2) ((ε/40)^2)
  have ha : 0<a := lt_min (by positivity) (by positivity)
  have haw : a≤w := (min_le_left _ _).trans (by linarith)
  have hs : Real.sqrt a≤ε/40 := by
    apply (Real.sqrt_le_sqrt (min_le_right _ _)).trans
    rw [Real.sqrt_sq (by positivity)]
  have hlim := PrimeBand.limit_at_level he (invSqrt_cont ha) ha.le hw' haw
  rw [invSqrt_integral ha haw] at hlim
  filter_upwards [window_eventual,Metric.tendsto_nhds.mp hlim _ (half_pos hε)] with X hX hh
  rw [Real.dist_eq] at hh ⊢
  rw [split_mass hX.log_pos haw ha]
  have htail := tail_bound hX.log_pos ha
  have hnn := sqrtMass_nn (X:=X) (w:=a)
  have hsa := Real.sqrt_nonneg a
  rw [abs_lt] at hh ⊢
  constructor <;> linarith only [hh.1,hh.2,htail,hnn,hsa,hs,hε]

#print axioms sqrtMass_limit
end EHReflect.Arithmetic.DirectMark224
