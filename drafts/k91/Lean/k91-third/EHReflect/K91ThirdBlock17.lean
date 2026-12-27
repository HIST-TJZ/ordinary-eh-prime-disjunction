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

theorem third_block_17 : ((131:ℝ)/9) * integralMom (error (error f)) [1,0,1] + ((-6:ℝ)) * integralMom (error (error f)) [1,0,2] + ((4:ℝ)/45) * integralMom (error (error f)) [1,0,3] + ((1:ℝ)/2) * integralMom (error (error f)) [1,1] + ((-113:ℝ)/30) * integralMom (error (error f)) [1,1,1] + ((3:ℝ)/5) * integralMom (error (error f)) [1,1,2] + ((-49:ℝ)/18) * integralMom (error (error f)) [1,2] + ((11:ℝ)/4) * integralMom (error (error f)) [1,3] + ((-38:ℝ)/45) * integralMom (error (error f)) [1,4] + ((-151:ℝ)/6) * integralMom (error (error f)) [2] + ((1:ℝ)) * integralMom (error (error f)) [2,0] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0] + ((229:ℝ)/30) * integralMom (error (error f)) [2,0,0,0] + ((-229:ℝ)/60) * integralMom (error (error f)) [2,0,0,1] + ((-206:ℝ)/45) * integralMom (error (error f)) [2,0,1] + ((-19:ℝ)/45) * integralMom (error (error f)) [2,0,2] + ((-35:ℝ)/36) * integralMom (error (error f)) [2,1] + ((2:ℝ)/45) * integralMom (error (error f)) [2,1,1] + ((53:ℝ)/45) * integralMom (error (error f)) [2,2] + ((-19:ℝ)/45) * integralMom (error (error f)) [2,3] + ((151:ℝ)/6) * integralMom (error (error f)) [3] + ((-3:ℝ)/4) * integralMom (error (error f)) [3,0] + ((-3:ℝ)/10) * integralMom (error (error f)) [3,0,0] + ((-229:ℝ)/60) * integralMom (error (error f)) [3,0,0,0] + ((-13:ℝ)/18) * integralMom (error (error f)) [3,0,1] + ((17:ℝ)/60) * integralMom (error (error f)) [3,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,1] + ((2:ℝ)/5) * integralMom (error (error f)) [1,0,2] + ((1:ℝ)/5) * integralMom (error (error f)) [1,1,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,2] + ((1:ℝ)/2) * integralMom (error (error f)) [1,0,3] + ((1:ℝ)/6) * integralMom (error (error f)) [1,1,2] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [1,1] + ((1:ℝ)/2) * integralMom (error (error f)) [1,2] + ((1:ℝ)/2) * integralMom (error (error f)) [2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [1,1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [1,1,2] + ((1:ℝ)/3) * integralMom (error (error f)) [2,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,2,1] = integralMom (error (error f)) [1,1,2] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [1,2] + ((3:ℝ)/5) * integralMom (error (error f)) [1,3] + ((2:ℝ)/5) * integralMom (error (error f)) [2,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [1,3] + ((2:ℝ)/3) * integralMom (error (error f)) [1,4] + ((1:ℝ)/3) * integralMom (error (error f)) [2,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [2] + ((1:ℝ)) * integralMom (error (error f)) [3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [2,0] + ((1:ℝ)/4) * integralMom (error (error f)) [2,1] + ((3:ℝ)/4) * integralMom (error (error f)) [3,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,0] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,1] + ((3:ℝ)/5) * integralMom (error (error f)) [3,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [2,1,0] = integralMom (error (error f)) [2,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,0,0] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0,1] + ((1:ℝ)/2) * integralMom (error (error f)) [3,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [2,0,1,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    have p1 : integralMom (error (error f)) [2,1,0,0] = integralMom (error (error f)) [2,0,0,1] := by
      exact secondSame_perm91 hf hs 2 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (error (error f)) [2,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,2] + ((1:ℝ)/6) * integralMom (error (error f)) [2,1,1] + ((1:ℝ)/2) * integralMom (error (error f)) [3,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error (error f)) [2,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,2] + ((3:ℝ)/5) * integralMom (error (error f)) [3,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-131:ℝ)/9) * row0 + ((8:ℝ)/45) * row1 + ((-1:ℝ)/2) * row2 + ((77:ℝ)/90) * row3 + ((89:ℝ)/36) * row4 + ((-19:ℝ)/15) * row5 + ((151:ℝ)/6) * row6 + ((-1:ℝ)) * row7 + ((-1:ℝ)/2) * row8 + ((-229:ℝ)/30) * row9 + ((-13:ℝ)/9) * row10 + ((17:ℝ)/36) * row11

#print axioms third_block_17
end
end EHReflect.Moments
