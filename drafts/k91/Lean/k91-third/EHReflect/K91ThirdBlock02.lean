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

theorem third_block_02 : ((-1:ℝ)/315) * thirdF91 f [0,0,0,0,4] + ((-181:ℝ)/4320) * thirdF91 f [0,0,0,1,1,1] + ((-4:ℝ)/189) * thirdF91 f [0,0,0,1,2] + ((-191:ℝ)/1260) * thirdF91 f [0,0,0,1,3] + ((229:ℝ)/1890) * thirdF91 f [0,0,1,1,1] + ((817:ℝ)/280) * thirdF91 f [0,0,1,3] + ((-131:ℝ)/80) * thirdF91 f [0,0,1,4] + ((157:ℝ)/18) * thirdF91 f [0,0,2] + ((-1583:ℝ)/2520) * thirdF91 f [0,0,2,2] + ((-139:ℝ)/45) * thirdF91 f [0,0,4] + ((-2:ℝ)/7) * thirdF91 f [0,0,5] + ((1:ℝ)) * thirdF91 f [0,1] + ((181:ℝ)/4320) * thirdF91 f [0,1,1,1,1] + ((39:ℝ)/28) * thirdF91 f [0,1,1,2] + ((-6767:ℝ)/5040) * thirdF91 f [0,1,1,3] + ((-157:ℝ)/45) * thirdF91 f [0,1,2] + ((-1591:ℝ)/3360) * thirdF91 f [0,1,2,2] + ((-157:ℝ)/90) * thirdF91 f [0,1,3] + ((-4:ℝ)/35) * thirdF91 f [0,1,4] + ((-2:ℝ)/3) * thirdF91 f [0,2] + ((-1:ℝ)/3) * thirdF91 f [1,1] + ((-39:ℝ)/224) * thirdF91 f [1,1,1,2] + ((8:ℝ)/315) * integralMom (error f) [0,0,0,4] + ((181:ℝ)/540) * integralMom (error f) [0,0,1,1,1] + ((83:ℝ)/90) * integralMom (error f) [1,0,0,2] + ((191:ℝ)/315) * integralMom (error f) [1,0,0,3] + ((-229:ℝ)/270) * integralMom (error f) [2,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * thirdF91 f [0,0,1,3] + ((1:ℝ)/2) * thirdF91 f [0,0,1,4] + ((1:ℝ)/4) * thirdF91 f [0,0,2,3] + ((1:ℝ)/4) * thirdF91 f [0,1,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,1,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,1,3] = thirdF91 f [0,1,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((2:ℝ)/3) * thirdF91 f [0,0,0,1,2] + ((1:ℝ)/3) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,1,3] + ((-7:ℝ)/3) * integralMom (error f) [2,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,1] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,1,2,0] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * thirdF91 f [0,0,0,0,4] + ((-1:ℝ)) * thirdF91 f [0,0,1,4] + ((-8:ℝ)) * integralMom (error f) [0,0,0,4] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [4] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * thirdF91 f [0,0,2] + ((3:ℝ)/5) * thirdF91 f [0,0,3] + ((2:ℝ)/5) * thirdF91 f [0,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,2] = thirdF91 f [0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * thirdF91 f [0,0,2,2] + ((3:ℝ)/4) * thirdF91 f [0,0,2,3] + ((1:ℝ)/4) * thirdF91 f [0,1,2,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,2,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,3,2] = thirdF91 f [0,0,2,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [1,0,2,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,1,2] + ((-1:ℝ)) * thirdF91 f [0,0,2,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,0,2] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,0,0,1,3] + ((-1:ℝ)) * thirdF91 f [0,0,2,3] + ((-4:ℝ)) * integralMom (error f) [1,0,0,3] = 0 := by
    have hv := thirdF_split91 hf hs [0,0] [3] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * thirdF91 f [0,0,3] + ((2:ℝ)/3) * thirdF91 f [0,0,4] + ((1:ℝ)/3) * thirdF91 f [0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,3] = thirdF91 f [0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [0,0,4] + ((5:ℝ)/7) * thirdF91 f [0,0,5] + ((2:ℝ)/7) * thirdF91 f [0,1,4] = 0 := by
    have hv := thirdF_mass91 hf [0,0,4] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [1,0,4] = thirdF91 f [0,1,4] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * thirdF91 f [0,1] + ((2:ℝ)/3) * thirdF91 f [0,2] + ((1:ℝ)/3) * thirdF91 f [1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * thirdF91 f [0,0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [0,1,1,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,1,1,1] = 0 := by
    have hv := thirdF_split91 hf hs [0] [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [0,1,1,2] + ((3:ℝ)/8) * thirdF91 f [0,1,1,3] + ((1:ℝ)/2) * thirdF91 f [0,1,2,2] + ((1:ℝ)/8) * thirdF91 f [1,1,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,1,1,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,2,1,2] = thirdF91 f [0,1,2,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-8269:ℝ)/2520) * row0 + ((229:ℝ)/630) * row1 + ((-1:ℝ)/315) * row2 + ((-157:ℝ)/18) * row3 + ((107:ℝ)/120) * row4 + ((-83:ℝ)/315) * row5 + ((-191:ℝ)/1260) * row6 + ((-157:ℝ)/30) * row7 + ((-2:ℝ)/5) * row8 + ((-1:ℝ)) * row9 + ((-181:ℝ)/4320) * row10 + ((-39:ℝ)/28) * row11

#print axioms third_block_02
end
end EHReflect.Moments
