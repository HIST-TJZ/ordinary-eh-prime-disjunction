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

theorem third_block_04 : ((77:ℝ)/60) * thirdF91 f [0,0,1,1] + ((335:ℝ)/1512) * thirdF91 f [0,0,1,1,1] + ((-1033:ℝ)/3024) * thirdF91 f [0,0,1,1,2] + ((-77:ℝ)/60) * thirdF91 f [0,0,1,2] + ((-867:ℝ)/280) * thirdF91 f [0,0,1,3] + ((167:ℝ)/112) * thirdF91 f [0,0,1,4] + ((-157:ℝ)/18) * thirdF91 f [0,0,2] + ((1583:ℝ)/2520) * thirdF91 f [0,0,2,2] + ((-109:ℝ)/2016) * thirdF91 f [0,1,1,1,1] + ((-77:ℝ)/60) * thirdF91 f [1,1,1] + ((39:ℝ)/224) * thirdF91 f [1,1,1,2] + ((77:ℝ)/60) * thirdF91 f [1,1,2] + ((4:ℝ)/35) * thirdF91 f [1,1,3] + ((1:ℝ)) * thirdF91 f [1,2] + ((-1583:ℝ)/2520) * thirdF91 f [1,2,2] + ((167:ℝ)/112) * thirdF91 f [1,2,3] + ((139:ℝ)/30) * thirdF91 f [1,3] + ((139:ℝ)/45) * thirdF91 f [2,2] + ((-77:ℝ)/12) * integralMom (error f) [0,1,1] + ((-335:ℝ)/216) * integralMom (error f) [0,1,1,1] + ((1033:ℝ)/378) * integralMom (error f) [0,1,1,2] + ((77:ℝ)/10) * integralMom (error f) [0,1,2] + ((867:ℝ)/40) * integralMom (error f) [0,1,3] + ((-167:ℝ)/14) * integralMom (error f) [0,1,4] + ((314:ℝ)/9) * integralMom (error f) [0,2] + ((-1583:ℝ)/360) * integralMom (error f) [0,2,2] + ((109:ℝ)/504) * integralMom (error f) [1,1,1,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1] + ((-5:ℝ)) * integralMom (error f) [0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * thirdF91 f [1,1,1,1] + ((1:ℝ)) * thirdF91 f [1,1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [1,1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,1,2,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,2,1,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [2,1,1,1] = thirdF91 f [1,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1,1] + ((-7:ℝ)) * integralMom (error f) [0,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-1:ℝ)) * thirdF91 f [1,1,1,2] + ((-8:ℝ)) * integralMom (error f) [0,1,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0,1,2] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,1,1,1,1] + ((-1:ℝ)) * thirdF91 f [1,1,1,2] + ((-4:ℝ)) * integralMom (error f) [1,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [1,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,1,1,0,1] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,1,1,0] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,1,2] + ((-1:ℝ)) * thirdF91 f [1,1,2] + ((-6:ℝ)) * integralMom (error f) [0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,0,2] = thirdF91 f [0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * thirdF91 f [1,1,3] + ((1:ℝ)/2) * thirdF91 f [1,1,4] + ((1:ℝ)/2) * thirdF91 f [1,2,3] = 0 := by
    have hv := thirdF_mass91 hf [1,1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,1,3] = thirdF91 f [1,2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,1,3] + ((-1:ℝ)) * thirdF91 f [1,1,3] + ((-7:ℝ)) * integralMom (error f) [0,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,0,1,4] + ((-1:ℝ)) * thirdF91 f [1,1,4] + ((-8:ℝ)) * integralMom (error f) [0,1,4] = 0 := by
    have hv := thirdF_split91 hf hs [] [1,4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [1,2] + ((3:ℝ)/5) * thirdF91 f [1,3] + ((2:ℝ)/5) * thirdF91 f [2,2] = 0 := by
    have hv := thirdF_mass91 hf [1,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,2] + ((-1:ℝ)) * thirdF91 f [1,2] + ((-4:ℝ)) * integralMom (error f) [0,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * thirdF91 f [0,0,2,2] + ((-1:ℝ)) * thirdF91 f [1,2,2] + ((-7:ℝ)) * integralMom (error f) [0,2,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((77:ℝ)/60) * row0 + ((-335:ℝ)/1512) * row1 + ((335:ℝ)/1512) * row2 + ((-1033:ℝ)/3024) * row3 + ((-109:ℝ)/2016) * row4 + ((-77:ℝ)/60) * row5 + ((167:ℝ)/56) * row6 + ((-867:ℝ)/280) * row7 + ((167:ℝ)/112) * row8 + ((139:ℝ)/18) * row9 + ((-157:ℝ)/18) * row10 + ((1583:ℝ)/2520) * row11

#print axioms third_block_04
end
end EHReflect.Moments
