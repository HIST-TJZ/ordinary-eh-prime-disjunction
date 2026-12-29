import EHReflect.K91TaperEnergy
import EHReflect.SmoothHalf
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology
open scoped ContDiff
theorem K0_support91 (x : ℝ) (hx : 1/4<x) : broadK091 x=0 := by
  unfold broadK091;rw [trim_zero91 hx.le,zero_mul]
theorem K0_ends91 : Ends broadK091 := fun x hx=>K0_support91 x (by linarith only [hx])
theorem K0_cost91 : ∃ B,SmoothCost 7 B broadK091 := Four.smooth_cost (trim_smooth91.mul broadKsmooth91) K0_support91 7
#print axioms K0_cost91
end EHReflect.Arithmetic.Frozen91
