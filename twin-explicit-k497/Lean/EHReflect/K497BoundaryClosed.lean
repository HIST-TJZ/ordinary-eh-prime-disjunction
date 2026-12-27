import EHReflect.K497TurnIntegral
import EHReflect.K497TurnTransfer
import EHReflect.K497BoundaryActual599
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open ABudget
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
theorem turn_upper_left {a : ℝ} (ha : a≤0) : (∫ x in a..0,turnPoly x^2)=0 := by
  rw [intervalIntegral.integral_of_le ha]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc,(Set.countable_singleton (0:ℝ)).ae_not_mem (volume.restrict (Ioc a 0))] with x hx hne
  rw [turnPoly_left (lt_of_le_of_ne hx.2 (by simpa using hne)),zero_pow (by decide : 2≠0)]
  rfl
theorem turn_upper_right {a : ℝ} (ha : 1≤a) : (∫ x in (1:ℝ)..a,turnPoly x^2)=0 := by
  rw [intervalIntegral.integral_of_le ha]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [turnPoly_right hx.1,zero_pow (by decide : 2≠0)]
  rfl
theorem turn_range_bound {a c : ℝ} (ha : a≤0) (hc : 0≤c) :
    (∫ x in a..c,turnPoly x^2)≤622747/10000 := by
  have hi (a b : ℝ) := (turnPoly_cont.pow 2).intervalIntegrable (μ:=volume) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi a 0) (hi 0 c),turn_upper_left ha,zero_add]
  rcases le_or_gt c 1 with hc'|hc'
  · exact (intervalIntegral.integral_mono_interval le_rfl hc hc' (Eventually.of_forall fun _=>sq_nonneg _) (hi 0 1)).trans turn_energy_full
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 1) (hi 1 c),turn_upper_right hc'.le,add_zero]
    exact turn_energy_full

theorem norm599_closed : BoundaryNorm599 := by
  constructor
  · unfold narrow
    rw [profile_energy_exact (by norm_num : (0:ℝ)<1/8)]
    exact (mul_le_mul_of_nonneg_left (turn_range_bound (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
  · unfold broad
    rw [profile_energy_exact (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left (turn_range_bound (by norm_num) (by norm_num)) (by norm_num)).trans (by norm_num)
#print axioms norm599_closed
end EHReflect.Resolution.K497
namespace EHReflect.Resolution.K497Integration
theorem boundaryClosed : BoundaryCertificate :=
  boundary_from_norm599 K497.norm599_closed
#print axioms boundaryClosed
end EHReflect.Resolution.K497Integration
