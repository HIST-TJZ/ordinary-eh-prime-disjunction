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

theorem third_block_16 : ((-229:ℝ)/30) * integralMom (error (error f)) [0,0,0,2] + ((229:ℝ)/60) * integralMom (error (error f)) [0,0,0,3] + ((13:ℝ)/4) * integralMom (error (error f)) [0,0,1,1] + ((17:ℝ)/45) * integralMom (error (error f)) [0,0,1,2] + ((-4:ℝ)/15) * integralMom (error (error f)) [0,0,3] + ((8:ℝ)/45) * integralMom (error (error f)) [0,0,4] + ((-31:ℝ)/12) * integralMom (error (error f)) [0,1,1] + ((-13:ℝ)/24) * integralMom (error (error f)) [0,1,1,1] + ((31:ℝ)/15) * integralMom (error (error f)) [0,1,2] + ((2:ℝ)/45) * integralMom (error (error f)) [0,1,3] + ((55:ℝ)/4) * integralMom (error (error f)) [0,3] + ((-55:ℝ)/6) * integralMom (error (error f)) [0,5] + ((4:ℝ)) * integralMom (error (error f)) [1] + ((3:ℝ)/2) * integralMom (error (error f)) [1,0] + ((86:ℝ)/3) * integralMom (error (error f)) [1,0,0] + ((10:ℝ)/3) * integralMom (error (error f)) [1,0,0,0] + ((5:ℝ)/12) * integralMom (error (error f)) [1,0,0,0,0] + ((-5:ℝ)/18) * integralMom (error (error f)) [1,0,0,0,1] + ((-147:ℝ)/10) * integralMom (error (error f)) [1,0,0,1] + ((991:ℝ)/180) * integralMom (error (error f)) [1,0,0,2] + ((-43:ℝ)/3) * integralMom (error (error f)) [1,0,1] + ((443:ℝ)/120) * integralMom (error (error f)) [1,0,1,1] + ((2:ℝ)/45) * integralMom (error (error f)) [1,0,3] + ((-1:ℝ)/2) * integralMom (error (error f)) [1,1] + ((31:ℝ)/60) * integralMom (error (error f)) [1,1,1] + ((-11:ℝ)/4) * integralMom (error (error f)) [1,3] + ((-11:ℝ)/6) * integralMom (error (error f)) [1,4] + ((-4:ℝ)) * integralMom (error (error f)) [2] + ((-1:ℝ)) * integralMom (error (error f)) [2,0] + ((-43:ℝ)/3) * integralMom (error (error f)) [2,0,0] + ((-4:ℝ)/3) * integralMom (error (error f)) [2,0,0,0] + ((-5:ℝ)/36) * integralMom (error (error f)) [2,0,0,0,0] + ((127:ℝ)/30) * integralMom (error (error f)) [2,0,0,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,0,2] + ((1:ℝ)/2) * integralMom (error (error f)) [0,0,0,3] + ((1:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,1,0,2] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [0,0,1,2] + ((1:ℝ)/6) * integralMom (error (error f)) [0,1,1,1] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,0,2,1] = integralMom (error (error f)) [0,0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [0,0,3] + ((2:ℝ)/3) * integralMom (error (error f)) [0,0,4] + ((1:ℝ)/6) * integralMom (error (error f)) [0,1,3] + ((1:ℝ)/6) * integralMom (error (error f)) [1,0,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [0,1,1] + ((4:ℝ)/5) * integralMom (error (error f)) [0,1,2] + ((1:ℝ)/5) * integralMom (error (error f)) [1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [0,2,1] = integralMom (error (error f)) [0,1,2] := by
      exact secondSame_perm91 hf hs 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [0,3] + ((4:ℝ)/5) * integralMom (error (error f)) [0,4] + ((1:ℝ)/5) * integralMom (error (error f)) [1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [0,4] + ((5:ℝ)/6) * integralMom (error (error f)) [0,5] + ((1:ℝ)/6) * integralMom (error (error f)) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [1] + ((1:ℝ)) * integralMom (error (error f)) [2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [1,0] + ((1:ℝ)/3) * integralMom (error (error f)) [1,1] + ((2:ℝ)/3) * integralMom (error (error f)) [2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0] + ((1:ℝ)/2) * integralMom (error (error f)) [1,0,1] + ((1:ℝ)/2) * integralMom (error (error f)) [2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,1,0] = integralMom (error (error f)) [1,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,0] + ((3:ℝ)/5) * integralMom (error (error f)) [1,0,0,1] + ((2:ℝ)/5) * integralMom (error (error f)) [2,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,0,1,0] = integralMom (error (error f)) [1,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p1 : integralMom (error (error f)) [1,1,0,0] = integralMom (error (error f)) [1,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,0,0] + ((2:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,0,0,1,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p1 : integralMom (error (error f)) [1,0,1,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    have p2 : integralMom (error (error f)) [1,1,0,0,0] = integralMom (error (error f)) [1,0,0,0,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error (error f)) [1,0,0,1] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,0,2] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,1,1] + ((1:ℝ)/3) * integralMom (error (error f)) [2,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[1,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [1,1,0,1] = integralMom (error (error f)) [1,0,1,1] := by
      exact secondSame_perm91 hf hs 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((229:ℝ)/30) * row0 + ((-13:ℝ)/4) * row1 + ((4:ℝ)/15) * row2 + ((31:ℝ)/12) * row3 + ((-55:ℝ)/4) * row4 + ((-11:ℝ)) * row5 + ((-4:ℝ)) * row6 + ((-3:ℝ)/2) * row7 + ((-86:ℝ)/3) * row8 + ((-10:ℝ)/3) * row9 + ((-5:ℝ)/12) * row10 + ((127:ℝ)/10) * row11

#print axioms third_block_16
end
end EHReflect.Moments
