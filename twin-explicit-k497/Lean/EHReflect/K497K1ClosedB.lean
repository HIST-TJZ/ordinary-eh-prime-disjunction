import EHReflect.K497K1ClosedBase
import EHReflect.K497K1TreeAggregateBF
import EHReflect.K497K1ProfileBoxes
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius
theorem broad_ref_closed : rankedRef 168 (gap/2) 1 broad ≤ 17/10 := by
  have h := ranked_grid_bound broadRegular (B:=104) (by norm_num) broadD_lip (N:=200) (by decide) lowBF highBF broad_box
  rw [bill_BF_closed,broadZeroAt,broadZero (by norm_num : (1:ℝ)/4≤1)] at h
  norm_num [Hscale,Wscale] at h ⊢
  linarith only [h]
#print axioms broad_ref_closed
end EHReflect.Resolution.K497
