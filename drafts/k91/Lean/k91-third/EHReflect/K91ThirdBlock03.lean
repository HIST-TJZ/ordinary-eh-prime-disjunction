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

theorem third_block_03 : ((202:ℝ)/315) * thirdF91 f [0,0,0,1,2] + ((187:ℝ)/1260) * thirdF91 f [0,0,0,1,3] + ((41:ℝ)/60) * thirdF91 f [0,0,0,3] + ((-77:ℝ)/60) * thirdF91 f [0,0,1,1] + ((-121:ℝ)/2520) * thirdF91 f [0,0,1,1,1] + ((1769:ℝ)/3360) * thirdF91 f [0,0,1,1,2] + ((-4:ℝ)/35) * thirdF91 f [0,0,1,3] + ((-1783:ℝ)/2520) * thirdF91 f [0,1,1,2] + ((-187:ℝ)/1260) * thirdF91 f [0,1,1,3] + ((77:ℝ)/60) * thirdF91 f [0,1,2] + ((-1769:ℝ)/3360) * thirdF91 f [0,1,2,2] + ((-41:ℝ)/60) * thirdF91 f [0,1,3] + ((8:ℝ)/35) * thirdF91 f [0,1,4] + ((2:ℝ)/3) * thirdF91 f [0,2] + ((1:ℝ)) * thirdF91 f [1] + ((1:ℝ)/3) * thirdF91 f [1,1] + ((77:ℝ)/60) * thirdF91 f [1,1,1] + ((-77:ℝ)/60) * thirdF91 f [1,1,2] + ((-1:ℝ)) * thirdF91 f [1,2] + ((-1:ℝ)) * thirdF91 f [2] + ((-202:ℝ)/45) * integralMom (error f) [0,0,1,2] + ((-374:ℝ)/315) * integralMom (error f) [0,0,1,3] + ((-41:ℝ)/10) * integralMom (error f) [0,0,3] + ((-2:ℝ)) * integralMom (error f) [0,1] + ((1:ℝ)) * integralMom (error f) [1,0] + ((77:ℝ)/24) * integralMom (error f) [1,0,1] + ((121:ℝ)/720) * integralMom (error f) [1,0,1,1] + ((-1769:ℝ)/840) * integralMom (error f) [1,0,1,2] + ((2:ℝ)/5) * integralMom (error f) [3,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((-7:ℝ)) * integralMom (error f) [0,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,1,0,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,1,1,0] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,1,3] + ((-1:ℝ)) * thirdF91 f [0,1,1,3] + ((-8:ℝ)) * integralMom (error f) [0,0,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,2] + ((-5:ℝ)/2) * integralMom (error f) [1,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,1] = thirdF91 f [0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,1,0] = thirdF91 f [0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,2,2] + ((-4:ℝ)) * integralMom (error f) [1,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,1,2] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,2,0,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,2,1,0] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,3] + ((-1:ℝ)) * thirdF91 f [0,1,3] + ((-6:ℝ)) * integralMom (error f) [0,0,3] = 0 := by
    have hv := thirdF_split91 hf hs [0] [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)/2) * thirdF91 f [0,0,1,3] + ((1:ℝ)/2) * thirdF91 f [0,1,1,2] + ((-1:ℝ)) * thirdF91 f [0,1,4] + ((-7:ℝ)/4) * integralMom (error f) [3,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,1] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,2,1] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [0,1,3,0] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,1] + ((-1:ℝ)) * thirdF91 f [0,2] + ((-3:ℝ)/2) * integralMom (error f) [1,0] = 0 := by
    have hv := thirdF_split91 hf hs [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0] = thirdF91 f [0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [1] + ((1:ℝ)) * thirdF91 f [2] = 0 := by
    have hv := thirdF_mass91 hf [1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [1,1] + ((1:ℝ)) * thirdF91 f [1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,1] = thirdF91 f [1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,1] + ((-1:ℝ)) * thirdF91 f [1,1] + ((-3:ℝ)) * integralMom (error f) [0,1] = 0 := by
    have hv := thirdF_split91 hf hs [1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0] = thirdF91 f [0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [1,1,1] + ((1:ℝ)) * thirdF91 f [1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,2,1] = thirdF91 f [1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [2,1,1] = thirdF91 f [1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((202:ℝ)/315) * row0 + ((-121:ℝ)/2520) * row1 + ((187:ℝ)/1260) * row2 + ((-77:ℝ)/60) * row3 + ((1769:ℝ)/3360) * row4 + ((41:ℝ)/60) * row5 + ((-8:ℝ)/35) * row6 + ((-2:ℝ)/3) * row7 + ((-1:ℝ)) * row8 + ((-1:ℝ)) * row9 + ((2:ℝ)/3) * row10 + ((-77:ℝ)/60) * row11

#print axioms third_block_03
end
end EHReflect.Moments
