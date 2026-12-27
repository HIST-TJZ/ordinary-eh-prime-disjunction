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

theorem third_block_00 : ((-91:ℝ)/108) * thirdF91 f [0,0,0,0,0,1] + ((-2839:ℝ)/15120) * thirdF91 f [0,0,0,0,0,1,1] + ((107:ℝ)/945) * thirdF91 f [0,0,0,0,0,2] + ((29:ℝ)/252) * thirdF91 f [0,0,0,0,1,1] + ((-613:ℝ)/15120) * thirdF91 f [0,0,0,0,1,2] + ((77:ℝ)/60) * thirdF91 f [0,0,0,0,2] + ((-17:ℝ)/180) * thirdF91 f [0,0,0,0,4] + ((91:ℝ)/108) * thirdF91 f [0,0,0,1,1] + ((-11:ℝ)/15) * thirdF91 f [0,0,0,1,2] + ((-17:ℝ)/180) * thirdF91 f [0,0,0,1,3] + ((-13:ℝ)/36) * thirdF91 f [0,0,1,1,1] + ((-1:ℝ)) * thirdF91 f [1] + ((-863:ℝ)/1890) * integralMom (error f) [0,0,0,0,0,0,1] + ((29:ℝ)/36) * integralMom (error f) [0,0,0,0,0,1] + ((91:ℝ)/36) * integralMom (error f) [1,0,0,0,0] + ((107:ℝ)/270) * integralMom (error f) [1,0,0,0,0,0] + ((863:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,0,0] + ((-613:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * thirdF91 f [0] = 0 := by
    simpa using thirdF_anchor91 f
  have row1 : ((-1:ℝ)) * thirdF91 f [0] + ((1:ℝ)) * thirdF91 f [1] = 0 := by
    have hv := thirdF_mass91 hf [0] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((1:ℝ)/4) * thirdF91 f [0,0,0,0,0,0,2] + ((3:ℝ)/4) * thirdF91 f [0,0,0,0,0,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,0,0,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,1,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [0,0,1,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p3 : thirdF91 f [0,1,0,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p4 : thirdF91 f [1,0,0,0,0,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2,p3,p4] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,0,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-8:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,0,2] + ((-7:ℝ)/2) * integralMom (error f) [1,0,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,1,1] + ((-7:ℝ)) * integralMom (error f) [0,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,0,0,0,1] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0,1] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,0,0,0,1,1,0] = thirdF91 f [0,0,0,0,0,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((3:ℝ)/7) * thirdF91 f [0,0,0,0,3] + ((4:ℝ)/7) * thirdF91 f [0,0,0,1,2] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,2] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,0,2] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * thirdF91 f [0,0,0,0,0,1] + ((-1:ℝ)) * thirdF91 f [0,0,0,0,2] + ((-3:ℝ)) * integralMom (error f) [1,0,0,0,0] = 0 := by
    have hv := thirdF_split91 hf hs [0,0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,0,1,0] = thirdF91 f [0,0,0,0,0,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * thirdF91 f [0,0,0,0,3] + ((1:ℝ)/2) * thirdF91 f [0,0,0,0,4] + ((1:ℝ)/2) * thirdF91 f [0,0,0,1,3] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,0,3] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,1,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,0,3] = thirdF91 f [0,0,0,1,3] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * thirdF91 f [0,0,0,1,1] + ((4:ℝ)/7) * thirdF91 f [0,0,0,1,2] + ((3:ℝ)/7) * thirdF91 f [0,0,1,1,1] = 0 := by
    have hv := thirdF_mass91 hf [0,0,0,1,1] (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : thirdF91 f [0,0,0,2,1] = thirdF91 f [0,0,0,1,2] := by
      exact thirdF_perm91 hf hs (by decide)
    have p1 : thirdF91 f [0,1,0,1,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    have p2 : thirdF91 f [1,0,0,1,1] = thirdF91 f [0,0,1,1,1] := by
      exact thirdF_perm91 hf hs (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  linear_combination ((-1:ℝ)) * row0 + ((-1:ℝ)) * row1 + ((-863:ℝ)/3780) * row2 + ((-863:ℝ)/15120) * row3 + ((863:ℝ)/15120) * row4 + ((-107:ℝ)/945) * row5 + ((-29:ℝ)/252) * row6 + ((613:ℝ)/15120) * row7 + ((-119:ℝ)/270) * row8 + ((-91:ℝ)/108) * row9 + ((-17:ℝ)/90) * row10 + ((-91:ℝ)/108) * row11

#print axioms third_block_00
end
end EHReflect.Moments
