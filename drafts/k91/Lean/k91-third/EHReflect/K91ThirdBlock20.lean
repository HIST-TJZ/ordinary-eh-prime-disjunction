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

theorem third_block_20 : ((-7:ℝ)/72) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((46:ℝ)/15) * integralMom (error (error f)) [0,0,0,0,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((-13:ℝ)/4) * integralMom (error (error f)) [0,0,1,1] + ((53:ℝ)/8) * integralMom (error (error f)) [0,0,1,2] + ((-49:ℝ)/18) * integralMom (error (error f)) [0,0,2] + ((-2:ℝ)/45) * integralMom (error (error f)) [0,0,4] + ((-31:ℝ)/36) * integralMom (error (error f)) [0,1,1] + ((-2263:ℝ)/120) * integralMom (error (error f)) [0,2,2] + ((-7:ℝ)/72) * integralMom (error (error f)) [1,0,0,0,0,0] + ((-1:ℝ)/18) * integralMom (error (error f)) [1,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [1,0,0,1] + ((-5:ℝ)/18) * integralMom (error (error f)) [1,0,0,2] + ((-31:ℝ)/36) * integralMom (error (error f)) [1,0,1] + ((6:ℝ)) * integralMom (error (error f)) [1,0,2] + ((13:ℝ)/4) * integralMom (error (error f)) [1,1,1] + ((53:ℝ)/6) * integralMom (error (error f)) [1,1,2] + ((49:ℝ)/18) * integralMom (error (error f)) [1,2] + ((2:ℝ)/45) * integralMom (error (error f)) [1,4] + ((5:ℝ)/36) * integralMom (error (error f)) [2,0,0,0,0] + ((5:ℝ)/9) * integralMom (error (error f)) [2,0,2] + ((31:ℝ)/18) * integralMom (error (error f)) [2,1] + ((1:ℝ)/6) * integralMom (error (error f)) [3,0,0,0] ≤ ((23609:ℝ)/120)*δ := by
  have row0 : ((1:ℝ)) * integralMom (error (error f)) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [0,0] [2] 0 (hS 3 2 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row1 : ((1:ℝ)) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)) * integralMom (error (error f)) [0,2,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [0] [2] 1 (hS 2 1 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [1,0,0,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,1] 0 (hS 3 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [1,0,2] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,2] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,1] + ((1:ℝ)) * integralMom (error (error f)) [1,1,1] ≤ ((5:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1,1] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)) * integralMom (error (error f)) [1,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1,2] 0 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [1,2] ≤ ((4:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [2] 0 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,4] + ((1:ℝ)) * integralMom (error (error f)) [1,4] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [4] 0 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row8 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,0,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [2,0,0,0,0] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,0,0] 1 (hS 4 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,0,0,0] = integralMom (error (error f)) [0,0,0,0,0,1] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row9 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,0,1,2] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,0,2] + ((1:ℝ)) * integralMom (error (error f)) [2,0,2] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,2] 1 (hS 2 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row10 : ((-1:ℝ)/2) * integralMom (error (error f)) [0,1,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,0,1] + ((1:ℝ)) * integralMom (error (error f)) [2,1] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [1] 1 (hS 1 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  have row11 : ((-1:ℝ)/3) * integralMom (error (error f)) [0,0,0,0,2] + ((-1:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((-1:ℝ)/3) * integralMom (error (error f)) [2,0,0,0,0] + ((1:ℝ)) * integralMom (error (error f)) [3,0,0,0] ≤ ((2:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.error_all hδ [] [0,0,0] 2 (hS 3 0 (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,0,0,0] = integralMom (error (error f)) [0,0,0,0,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    have h := (abs_le.mp hv).1
    linarith only [h]
  linear_combination ((281:ℝ)/90) * row0 + ((2263:ℝ)/120) * row1 + ((1:ℝ)) * row2 + ((6:ℝ)) * row3 + ((13:ℝ)/4) * row4 + ((53:ℝ)/6) * row5 + ((49:ℝ)/18) * row6 + ((2:ℝ)/45) * row7 + ((7:ℝ)/36) * row8 + ((5:ℝ)/9) * row9 + ((31:ℝ)/18) * row10 + ((1:ℝ)/6) * row11

#print axioms third_block_20
end
end EHReflect.Moments
