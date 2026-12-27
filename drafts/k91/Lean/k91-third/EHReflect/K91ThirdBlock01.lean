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

theorem third_block_01 : ((91:ℝ)/108) * thirdF91 f [0,0,0,0,0,1] + ((2839:ℝ)/15120) * thirdF91 f [0,0,0,0,0,1,1] + ((-107:ℝ)/945) * thirdF91 f [0,0,0,0,0,2] + ((-29:ℝ)/252) * thirdF91 f [0,0,0,0,1,1] + ((613:ℝ)/15120) * thirdF91 f [0,0,0,0,1,2] + ((-77:ℝ)/60) * thirdF91 f [0,0,0,0,2] + ((41:ℝ)/420) * thirdF91 f [0,0,0,0,4] + ((-91:ℝ)/108) * thirdF91 f [0,0,0,1,1] + ((181:ℝ)/4320) * thirdF91 f [0,0,0,1,1,1] + ((107:ℝ)/945) * thirdF91 f [0,0,0,1,2] + ((41:ℝ)/420) * thirdF91 f [0,0,0,1,3] + ((-41:ℝ)/60) * thirdF91 f [0,0,0,3] + ((251:ℝ)/3780) * thirdF91 f [0,0,1,1,1] + ((-5591:ℝ)/30240) * thirdF91 f [0,0,1,1,2] + ((77:ℝ)/60) * thirdF91 f [0,0,1,2] + ((41:ℝ)/140) * thirdF91 f [0,0,1,3] + ((41:ℝ)/280) * thirdF91 f [0,0,1,4] + ((23:ℝ)/1890) * thirdF91 f [0,1,1,1,1] + ((-91:ℝ)/18) * integralMom (error f) [0,0,0,0,1] + ((-2839:ℝ)/1890) * integralMom (error f) [0,0,0,0,1,1] + ((107:ℝ)/135) * integralMom (error f) [0,0,0,0,2] + ((29:ℝ)/36) * integralMom (error f) [0,0,0,1,1] + ((25:ℝ)/378) * integralMom (error f) [0,0,0,1,2] + ((77:ℝ)/10) * integralMom (error f) [0,0,0,2] + ((-41:ℝ)/210) * integralMom (error f) [1,0,0,0,2] + ((-463:ℝ)/504) * integralMom (error f) [1,0,0,1,1] + ((-41:ℝ)/105) * integralMom (error f) [4,0,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,1] + ((-6:ℝ)) * integralMom (error f) [0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,1,0,0] = thirdF91 f [0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,1] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,1,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-7:ℝ)) * integralMom (error f) [0,0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,2,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,2] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,2,0,1] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,2,1,0] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * thirdF91 f [0,0,0,3] + ((4:ℝ)/7) * thirdF91 f [0,0,0,4] + ((3:ℝ)/7) * thirdF91 f [0,0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,0,3] = thirdF91 f [0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * thirdF91 f [0,0,0,4] + ((5:ℝ)/8) * thirdF91 f [0,0,0,5] + ((3:ℝ)/8) * thirdF91 f [0,0,1,4] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,4] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,1,0,4] = thirdF91 f [0,0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,0,4] = thirdF91 f [0,0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((2:ℝ)/5) * thirdF91 f [0,0,0,0,4] + ((2:ℝ)/5) * thirdF91 f [0,0,0,1,3] + ((1:ℝ)/5) * thirdF91 f [0,0,0,2,2] + ((-1:ℝ)) * thirdF91 f [0,0,0,5] + ((-8:ℝ)/5) * integralMom (error f) [4,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,3,1] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,4,0] = thirdF91 f [0,0,0,0,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((3:ℝ)/4) * thirdF91 f [0,0,1,1,2] + ((1:ℝ)/4) * thirdF91 f [0,1,1,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,1,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,2,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,2,1,1] = thirdF91 f [0,0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,1,1,1] = thirdF91 f [0,1,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,1] + ((-7:ℝ)) * integralMom (error f) [0,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-8:ℝ)) * integralMom (error f) [0,0,0,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,0,2] = thirdF91 f [0,0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,1,0,1] = thirdF91 f [0,0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,1,1,1,0] = thirdF91 f [0,0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((-1:ℝ)) * thirdF91 f [0,0,1,2] + ((-6:ℝ)) * integralMom (error f) [0,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((91:ℝ)/108) * row0 + ((2839:ℝ)/15120) * row1 + ((-107:ℝ)/945) * row2 + ((41:ℝ)/840) * row3 + ((41:ℝ)/60) * row4 + ((41:ℝ)/105) * row5 + ((41:ℝ)/168) * row6 + ((46:ℝ)/945) * row7 + ((-29:ℝ)/252) * row8 + ((-25:ℝ)/3024) * row9 + ((463:ℝ)/2016) * row10 + ((-77:ℝ)/60) * row11

#print axioms third_block_01
end
end EHReflect.Moments
