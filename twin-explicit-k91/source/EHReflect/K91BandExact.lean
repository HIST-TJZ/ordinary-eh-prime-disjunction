import EHReflect.K91BandBridge
import EHReflect.NaturalOrder
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Moments Moments.Completion
open scoped ContDiff

def bandThird91 (d : ℝ) : Set Parts := {t | t.getD 2 0 ∈ Ioc d (2*d)}

theorem bandThird_meas (d : ℝ) : MeasurableSet (bandThird91 d) :=
  measurableSet_Ioc.preimage (coord_meas 2)

theorem band_branch_point {a : Parts→ℝ} (d x : ℝ) :
    branch 0 ((bandThird91 d).indicator a) [1-x,x] =
      (Ioc d (2*d)).indicator (fun x=>branch 0 a [1-x,x]) x := by
  by_cases hx : x∈Ioc d (2*d)
  · rw [indicator_of_mem hx,branch_zero,branch_zero]
    apply intervalIntegral.integral_congr
    intro v hv
    change (bandThird91 d).indicator a [v,1-x-v,x]=a [v,1-x-v,x]
    rw [indicator_of_mem]
    exact hx
  · rw [indicator_of_not_mem hx,branch_zero]
    have he : (fun v=>(bandThird91 d).indicator a (v::(1-x-v)::[x]))=(fun _=>0) := by
      funext v
      apply indicator_of_not_mem
      exact hx
    change (∫ v in (0:ℝ)..(1-x),(bandThird91 d).indicator a (v::(1-x-v)::[x]))=0
    rw [he]
    simp

theorem branchBand_eq91 {a : Parts→ℝ} (ha : AllTests a) {d : ℝ} (hd : 0<d) (hu : 2*d≤1) :
    branchBand91 a d = ∫ l,(bandThird91 d).indicator a l ∂simplex 2 1 := by
  let F := (bandThird91 d).indicator a
  have hF : STest 3 F := (ha 3).indicator (bandThird_meas d)
  have hf := hF.branch_test (show 0<2 by decide)
  have he := bring_ok (le_refl 1) 1 zero_le_one le_rfl (branch 0 F) hf
  rw [hF.branch_first zero_le_one le_rfl] at he
  have hg := hf.rearrange (bring_meas 1) (fun t ht=>bring_perm (by omega))
  rw [hg.rank_two zero_le_one le_rfl] at he
  have heq : (fun x=>branch 0 F (bring 1 [x,1-x])) = fun x=>branch 0 F [1-x,x] := by
    funext x
    simp [bring,skipAt]
  rw [heq] at he
  simp only [F,band_branch_point] at he
  rw [←he]
  unfold branchBand91
  rw [intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le (by linarith [hd] : d≤2*d)]
  rw [integral_indicator measurableSet_Ioc]
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (Ioc_subset_Ioc hd.le hu)]
#print axioms branchBand_eq91
end EHReflect.Resolution.ABudget
