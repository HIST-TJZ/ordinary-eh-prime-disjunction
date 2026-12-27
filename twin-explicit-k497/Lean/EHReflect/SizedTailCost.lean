import EHReflect.SizedTail

/-! A dyadic exponent of three per smoothing step suffices for the arithmetic mixed tail. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower

theorem upCap (i : ℕ) : Up 2 (cap (secondPrice i)) (134+2*i) := by
  have ht := (upOne (le_refl (2:ℝ))).add (up2Pow (60+i))
  have hu := (up2 22 5 (by norm_num) (by norm_num)).mul ht
  exact ((up2 4 2 (by norm_num) (by norm_num)).mul (hu.pow 2)).raise (by omega)

theorem upCost {i j k : ℕ} (h : k ≤ j) (hi : i ≤ j) :
    Up 2 (unitCost (secondPrice i) ceiling (edge j k)) (182+3*j) := by
  have hs : Up 2 ceiling 34 := up2Pow _
  have hu := (up2 3 2 (by norm_num) (by norm_num)).mul (upCap i)
  have hv := ((up2 4 2 (by norm_num) (by norm_num)).mul hs).div (downEdge h)
  exact (((upBase (le_refl (2:ℝ))).mul (hu.mul hv)).add (upOne le_rfl)).raise (by omega)

theorem tailPaid {j k J : ℕ} (h : k ≤ j) (hJ : 190+3*j ≤ J) :
    8*Four.dy J*tailCost j k ≤ 1/8 := by
  have u := (upCost h (le_refl j)).add (upCost h h)
  exact (((up2 8 3 (by norm_num) (by norm_num)).mul (upDy J)).mul u).eighth (by omega)

#print axioms upCap
#print axioms upCost
#print axioms tailPaid

end EHReflect.Resolution.SizedLimit
