import EHReflect.K497K1ClosedBase
import EHReflect.K497K1TreeAggregateHF
import EHReflect.K497K1ProfileBoxes
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology Set Finset MeasureTheory Grid Four Mirror Weighted Separate Radius
theorem reflect_ref_closed : rankedRef 168 (gap/2) 1 reflect ≤ 7/4 := by
  have h := ranked_grid_bound reflectRegular (B:=416) (by norm_num) reflectD_lip (N:=800) (by decide) lowHF highHF reflect_box
  have h0 : reflect 0=1/2 := by
    unfold reflect
    rw [narrowZeroAt]
    norm_num
    rw [narrowZero (by norm_num : (7:ℝ)/16≤1)]
    norm_num
  rw [bill_HF_closed,h0,reflectZero (by norm_num : (11:ℝ)/16≤1)] at h
  norm_num [Hscale,Wscale] at h ⊢
  linarith only [h]
#print axioms reflect_ref_closed
end EHReflect.Resolution.K497
