import EHReflect.MarkTail

/-! The arithmetic tail now costs one reciprocal width. It used to cost three. -/
noncomputable section
namespace EHReflect.Resolution.Marked
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tower SizedLimit

theorem cap_bound : Up 2 (SizedLimit.cap Marked.price) 134 := by
  exact SizedLimit.upCap 0

theorem unit_bound {j k : ℕ} (h : k ≤ j) :
    Up 2 (unitCost Marked.price ceiling (edge j k)) (182+j) := by
  have hs : Up 2 ceiling 34 := up2Pow _
  have hu := (up2 3 2 (by norm_num) (by norm_num)).mul cap_bound
  have hv := ((up2 4 2 (by norm_num) (by norm_num)).mul hs).div (downEdge h)
  exact (((upBase (le_refl (2:ℝ))).mul (hu.mul hv)).add (upOne le_rfl)).raise (by omega)

theorem paid {j k J : ℕ} (h : k ≤ j) (hJ : 190+j ≤ J) :
    8*Four.dy J*Marked.cost j k ≤ 1/8 := by
  have u := (unit_bound h).add (unit_bound h)
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (upDy J)).mul u).eighth (by omega)

#print axioms cap_bound
#print axioms unit_bound
#print axioms paid

end EHReflect.Resolution.Marked
