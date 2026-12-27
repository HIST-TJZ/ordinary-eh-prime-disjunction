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

theorem third_block_05 : ((139:ℝ)/45) * thirdF91 f [0,0,4] + ((2:ℝ)/7) * thirdF91 f [0,0,5] + ((-1:ℝ)) * thirdF91 f [0,1] + ((-1727:ℝ)/2520) * thirdF91 f [0,1,1,2] + ((167:ℝ)/112) * thirdF91 f [0,1,1,3] + ((397:ℝ)/180) * thirdF91 f [0,1,2] + ((1:ℝ)) * thirdF91 f [0,1,2,2] + ((437:ℝ)/180) * thirdF91 f [0,1,3] + ((-4:ℝ)/35) * thirdF91 f [0,1,4] + ((-4:ℝ)/35) * thirdF91 f [1,1,3] + ((1583:ℝ)/2520) * thirdF91 f [1,2,2] + ((-167:ℝ)/112) * thirdF91 f [1,2,3] + ((-139:ℝ)/30) * thirdF91 f [1,3] + ((1:ℝ)) * thirdF91 f [2] + ((-139:ℝ)/45) * thirdF91 f [2,2] + ((-1:ℝ)) * thirdF91 f [2,2,2] + ((-4:ℝ)) * integralMom (error f) [0,0] + ((2:ℝ)) * integralMom (error f) [0,1] + ((-278:ℝ)/15) * integralMom (error f) [0,4] + ((-2:ℝ)) * integralMom (error f) [0,5] + ((1:ℝ)) * integralMom (error f) [1] + ((2:ℝ)) * integralMom (error f) [1,0] + ((1727:ℝ)/720) * integralMom (error f) [1,1,2] + ((-167:ℝ)/28) * integralMom (error f) [1,1,3] + ((-397:ℝ)/72) * integralMom (error f) [1,2] + ((-4:ℝ)) * integralMom (error f) [1,2,2] + ((-437:ℝ)/60) * integralMom (error f) [1,3] + ((2:ℝ)/5) * integralMom (error f) [4,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0,1,1,2] + ((-1:ℝ)) * thirdF91 f [1,2,2] + ((-7:ℝ)/2) * integralMom (error f) [1,1,2] = 0 := by
    have hv := thirdF_split91 hf hs [1] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,2] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,0,2] = thirdF91 f [0,1,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * thirdF91 f [0,1,1,3] + ((-1:ℝ)) * thirdF91 f [1,2,3] + ((-4:ℝ)) * integralMom (error f) [1,1,3] = 0 := by
    have hv := thirdF_split91 hf hs [1] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,1,0,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * thirdF91 f [1,3] + ((2:ℝ)/3) * thirdF91 f [1,4] + ((1:ℝ)/3) * thirdF91 f [2,3] = 0 := by
    have hv := thirdF_mass91 hf [1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,4] + ((-1:ℝ)) * thirdF91 f [1,4] + ((-6:ℝ)) * integralMom (error f) [0,4] = 0 := by
    have hv := thirdF_split91 hf hs [] [4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,5] + ((-1:ℝ)) * thirdF91 f [1,5] + ((-7:ℝ)) * integralMom (error f) [0,5] = 0 := by
    have hv := thirdF_split91 hf hs [] [5] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((2:ℝ)/5) * thirdF91 f [0,1,4] + ((2:ℝ)/5) * thirdF91 f [1,1,3] + ((1:ℝ)/5) * thirdF91 f [1,2,2] + ((-1:ℝ)) * thirdF91 f [1,5] + ((-7:ℝ)/5) * integralMom (error f) [4,1] = 0 := by
    have hv := thirdF_split91 hf hs [1] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,4] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,3,1] = thirdF91 f [1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,4,0] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,1] + ((-1:ℝ)) * thirdF91 f [2] + ((-1:ℝ)) * integralMom (error f) [1] = 0 := by
    have hv := thirdF_split91 hf hs [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0] = thirdF91 f [0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [2,2] + ((1:ℝ)) * thirdF91 f [2,3] = 0 := by
    have hv := thirdF_mass91 hf [2,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [3,2] = thirdF91 f [2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * thirdF91 f [0,1,2] + ((-1:ℝ)) * thirdF91 f [2,2] + ((-5:ℝ)/2) * integralMom (error f) [1,2] = 0 := by
    have hv := thirdF_split91 hf hs [] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,2] = thirdF91 f [0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,1,2,2] + ((-1:ℝ)) * thirdF91 f [2,2,2] + ((-4:ℝ)) * integralMom (error f) [1,2,2] = 0 := by
    have hv := thirdF_split91 hf hs [2] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [2,0,1,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [2,1,0,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,1,3] + ((-1:ℝ)) * thirdF91 f [2,3] + ((-3:ℝ)) * integralMom (error f) [1,3] = 0 := by
    have hv := thirdF_split91 hf hs [] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,3] = thirdF91 f [0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [0,0] + ((1:ℝ)/2) * integralMom (error f) [0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-1727:ℝ)/2520) * row0 + ((167:ℝ)/112) * row1 + ((139:ℝ)/30) * row2 + ((139:ℝ)/45) * row3 + ((2:ℝ)/7) * row4 + ((-2:ℝ)/7) * row5 + ((-1:ℝ)) * row6 + ((53:ℝ)/60) * row7 + ((397:ℝ)/180) * row8 + ((1:ℝ)) * row9 + ((437:ℝ)/180) * row10 + ((4:ℝ)) * row11

#print axioms third_block_05
end
end EHReflect.Moments
