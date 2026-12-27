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

theorem third_block_07 : ((-43:ℝ)/6) * integralMom (error f) [0,0,0,1] + ((-583:ℝ)/1512) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)) * integralMom (error f) [0,0,1] + ((911:ℝ)/90) * integralMom (error f) [0,0,1,1] + ((-1121:ℝ)/1890) * integralMom (error f) [0,0,1,1,1] + ((6:ℝ)/5) * integralMom (error f) [0,0,1,3] + ((-77:ℝ)/6) * integralMom (error f) [0,0,2] + ((2263:ℝ)/840) * integralMom (error f) [0,0,2,2] + ((12:ℝ)) * integralMom (error f) [0,0,3] + ((-110:ℝ)/27) * integralMom (error f) [0,1,1,2] + ((14:ℝ)/5) * integralMom (error f) [0,1,2] + ((-867:ℝ)/40) * integralMom (error f) [0,1,3] + ((2309:ℝ)/210) * integralMom (error f) [0,1,4] + ((-151:ℝ)/6) * integralMom (error f) [0,2] + ((1583:ℝ)/360) * integralMom (error f) [0,2,2] + ((-7:ℝ)/5) * integralMom (error f) [0,2,3] + ((145:ℝ)/8) * integralMom (error f) [0,3] + ((4:ℝ)) * integralMom (error f) [1,0,2] + ((-803:ℝ)/540) * integralMom (error f) [1,1,2] + ((6197:ℝ)/2520) * integralMom (error f) [1,1,3] + ((145:ℝ)/24) * integralMom (error f) [1,2] + ((-7961:ℝ)/7560) * integralMom (error f) [1,2,2] + ((-1321:ℝ)/54) * integralMom (side (error f)) [0,0,1,2] + ((-3:ℝ)/2) * integralMom (side (error f)) [0,1] + ((43:ℝ)/3) * integralMom (side (error f)) [0,1,0] + ((2263:ℝ)/240) * integralMom (side (error f)) [0,1,0,2] + ((-911:ℝ)/36) * integralMom (side (error f)) [0,1,1] + ((1121:ℝ)/270) * integralMom (side (error f)) [0,2,0,1] + ((73:ℝ)/36) * integralMom (side (error f)) [0,3,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((2:ℝ)/3) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/3) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)) * integralMom (error f) [0,0,1,3] + ((-7:ℝ)/3) * integralMom (side (error f)) [0,2,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0,1] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,0,1,2,0] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [0,0,2] + ((3:ℝ)/5) * integralMom (error f) [0,0,3] + ((1:ℝ)/5) * integralMom (error f) [0,1,2] + ((1:ℝ)/5) * integralMom (error f) [1,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,0,2] + ((-2:ℝ)) * integralMom (side (error f)) [0,1,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0] = integralMom (error f) [0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,0,2,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [0,1,0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [0] [2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,0,1,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,1,1,2] + ((-7:ℝ)) * integralMom (side (error f)) [0,0,1,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [0,1,2] + ((1:ℝ)/2) * integralMom (error f) [0,1,3] + ((1:ℝ)/3) * integralMom (error f) [0,2,2] + ((1:ℝ)/6) * integralMom (error f) [1,1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,1,2] + ((-5:ℝ)/2) * integralMom (side (error f)) [0,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,1,1,0] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [0,1,3] + ((4:ℝ)/7) * integralMom (error f) [0,1,4] + ((2:ℝ)/7) * integralMom (error f) [0,2,3] + ((1:ℝ)/7) * integralMom (error f) [1,1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,3] + ((1:ℝ)/2) * integralMom (error f) [0,1,1,2] + ((-1:ℝ)) * integralMom (error f) [0,1,4] + ((-7:ℝ)/4) * integralMom (side (error f)) [0,3,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [1] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,3] = integralMom (error f) [0,0,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,1,2,1] = integralMom (error f) [0,1,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p2 : integralMom (error f) [0,1,3,0] = integralMom (error f) [0,0,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error f) [0,2] + ((3:ℝ)/4) * integralMom (error f) [0,3] + ((1:ℝ)/4) * integralMom (error f) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,1] + ((-1:ℝ)) * integralMom (error f) [0,2] + ((-3:ℝ)/2) * integralMom (side (error f)) [0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0] = integralMom (error f) [0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [0,2,2] + ((6:ℝ)/7) * integralMom (error f) [0,2,3] + ((1:ℝ)/7) * integralMom (error f) [1,2,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,2] = integralMom (error f) [0,2,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-1121:ℝ)/630) * row0 + ((20:ℝ)) * row1 + ((-43:ℝ)/6) * row2 + ((-2263:ℝ)/840) * row3 + ((1321:ℝ)/378) * row4 + ((-803:ℝ)/90) * row5 + ((911:ℝ)/90) * row6 + ((6197:ℝ)/360) * row7 + ((-73:ℝ)/63) * row8 + ((145:ℝ)/6) * row9 + ((1:ℝ)) * row10 + ((-7961:ℝ)/1080) * row11

#print axioms third_block_07
end
end EHReflect.Moments
