import EHReflect.K91ThirdMoments
import Mathlib.Tactic.LinearCombination
namespace EHReflect.Moments
open MeasureTheory Set Filter Finset
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 4096
variable {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {δ : ℝ} (hδ : 0≤δ)
    (hS : ∀ (k i : ℕ), i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (error (error f)) t|≤δ)
    (hD : ∀ (k i : ℕ), 1 ≤ i → i ≤ k → k+1 ≤ 7 → ∀ᵐ t ∂simplex k 1, |defect i (side (error f)) t|≤δ)
include hf hs hδ hS hD

theorem third_block_21 : ((-1:ℝ)/12) * integralMom (error (error f)) [0,0,0,3] + ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((-2:ℝ)/15) * integralMom (error (error f)) [0,0,4] + ((-2:ℝ)/45) * integralMom (error (error f)) [0,1,3] + ((-1:ℝ)/6) * integralMom (error (error f)) [0,5] + ((-1:ℝ)/12) * integralMom (error (error f)) [1,0,0,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((-2:ℝ)/15) * integralMom (error (error f)) [1,0,3] + ((-2:ℝ)/45) * integralMom (error (error f)) [1,1,2] + ((-1:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-5:ℝ)/12) * integralMom (error (error f)) [2,0,0,1] + ((-2:ℝ)/15) * integralMom (error (error f)) [2,0,2] + ((-2:ℝ)/45) * integralMom (error (error f)) [2,1,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [2,3] + ((-1:ℝ)/12) * integralMom (error (error f)) [3,0,0,0] + ((37:ℝ)/45) * integralMom (error (error f)) [3,0,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [3,2] + ((1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((1:ℝ)/90) * integralMom (error (error f)) [4,1] + ((1:ℝ)/2) * integralMom (error (error f)) [5,0] + ((1:ℝ)) * integralMom (error (error f)) [6] + ((7:ℝ)/54) * integralMom (side (error f)) [0,0,0,0,0,1] + ((-35:ℝ)/6) * integralMom (side (error f)) [0,0,0,0,1] + ((-91:ℝ)/90) * integralMom (side (error f)) [0,0,0,0,2] + ((70:ℝ)/9) * integralMom (side (error f)) [0,0,0,2] + ((35:ℝ)/6) * integralMom (side (error f)) [0,0,1,1] + ((1111:ℝ)/54) * integralMom (side (error f)) [0,0,1,2] + ((7:ℝ)/54) * integralMom (side (error f)) [0,1,0,0,0,0] + ((35:ℝ)/18) * integralMom (side (error f)) [0,1,0,0,1] + ((-3937:ℝ)/270) * integralMom (side (error f)) [0,1,0,2] + ((-70:ℝ)/9) * integralMom (side (error f)) [0,1,2] + ((-7:ℝ)/27) * integralMom (side (error f)) [0,2,0,0,0] + ((-187:ℝ)/27) * integralMom (side (error f)) [0,2,2] ≤ ((5387:ℝ)/18)*δ := by
  have row0 : ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((-1:ℝ)/3) * integralMom (error (error f)) [2,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [3,0,1] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,1] 2 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,0,1] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,1] = integralMom (error (error f)) [1,0,1,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row1 : ((-1:ℝ)/4) * integralMom (error (error f)) [0,0,0,3] + ((-1:ℝ)/4) * integralMom (error (error f)) [1,0,0,2] + ((-1:ℝ)/4) * integralMom (error (error f)) [2,0,0,1] + ((-1:ℝ)/4) * integralMom (error (error f)) [3,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [4,0,0] ≤ ((3:ℝ)/2)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0] 3 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,3,0,0] = integralMom (error (error f)) [0,0,0,3] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,2,0,0] = integralMom (error (error f)) [1,0,0,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [2,1,0,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0,p1,p2] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row2 : ((-1:ℝ)/4) * integralMom (error (error f)) [0,1,3] + ((-1:ℝ)/4) * integralMom (error (error f)) [1,1,2] + ((-1:ℝ)/4) * integralMom (error (error f)) [2,1,1] + ((-1:ℝ)/4) * integralMom (error (error f)) [3,0,1] + ((1:ℝ)) * integralMom (error (error f)) [4,1] ≤ ((3:ℝ)/2)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1] 3 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,3,1] = integralMom (error (error f)) [0,1,3] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,2,1] = integralMom (error (error f)) [1,1,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row3 : ((-1:ℝ)/5) * integralMom (error (error f)) [0,0,4] + ((-1:ℝ)/5) * integralMom (error (error f)) [1,0,3] + ((-1:ℝ)/5) * integralMom (error (error f)) [2,0,2] + ((-1:ℝ)/5) * integralMom (error (error f)) [3,0,1] + ((-1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((1:ℝ)) * integralMom (error (error f)) [5,0] ≤ ((6:ℝ)/5)*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0] 4 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,4,0] = integralMom (error (error f)) [0,0,4] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,3,0] = integralMom (error (error f)) [1,0,3] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [2,2,0] = integralMom (error (error f)) [2,0,2] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    have p3 : integralMom (error (error f)) [3,1,0] = integralMom (error (error f)) [3,0,1] := by
      exact secondSame_perm91 hf hs 3 (by decide)
    simp only [p0,p1,p2,p3] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row4 : ((-1:ℝ)/6) * integralMom (error (error f)) [0,5] + ((-1:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-1:ℝ)/6) * integralMom (error (error f)) [2,3] + ((-1:ℝ)/6) * integralMom (error (error f)) [3,2] + ((-1:ℝ)/6) * integralMom (error (error f)) [4,1] + ((-1:ℝ)/6) * integralMom (error (error f)) [5,0] + ((1:ℝ)) * integralMom (error (error f)) [6] ≤ ((1:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [] 5 (hS 0 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row5 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,1] + ((1:ℝ)) * integralMom (side (error f)) [0,0,1,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,0] [1] 0 (hD 3 2 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row6 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,2] + ((1:ℝ)) * integralMom (side (error f)) [0,0,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,0] [2] 0 (hD 3 2 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row7 : ((1:ℝ)) * integralMom (side (error f)) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [0,2] 0 (hD 3 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row8 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0,1,0] [] 1 (hD 3 3 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,1,0,1,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row9 : ((1:ℝ)) * integralMom (side (error f)) [0,0,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,1,2] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [2] 0 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row10 : ((1:ℝ)/2) * integralMom (side (error f)) [0,0,0,0,0,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,0,0] + ((-1:ℝ)) * integralMom (side (error f)) [0,2,0,0,0] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [0,0,0] 1 (hD 4 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,1,0,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row11 : ((1:ℝ)/2) * integralMom (side (error f)) [0,0,1,2] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [0,2,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [0] [2] 1 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  linear_combination ((1:ℝ)) * row0 + ((1:ℝ)/3) * row1 + ((8:ℝ)/45) * row2 + ((2:ℝ)/3) * row3 + ((1:ℝ)) * row4 + ((35:ℝ)/6) * row5 + ((154:ℝ)/9) * row6 + ((161:ℝ)/10) * row7 + ((35:ℝ)/18) * row8 + ((70:ℝ)/9) * row9 + ((7:ℝ)/27) * row10 + ((187:ℝ)/27) * row11

#print axioms third_block_21
end
end EHReflect.Moments
