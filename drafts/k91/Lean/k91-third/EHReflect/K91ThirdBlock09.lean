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

theorem third_block_09 : ((-1:ℝ)/6) * integralMom (error f) [0,0,0,0,0,1] + ((46:ℝ)/105) * integralMom (error f) [0,0,0,0,0,2] + ((-409:ℝ)/180) * integralMom (error f) [0,0,0,0,2] + ((8:ℝ)/15) * integralMom (error f) [0,0,0,0,3] + ((343:ℝ)/360) * integralMom (error f) [0,0,0,1,2] + ((-79:ℝ)/36) * integralMom (error f) [1,0,0,0,0] + ((-76:ℝ)/135) * integralMom (error f) [1,0,0,0,0,0] + ((-863:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,0,0] + ((1003:ℝ)/3780) * integralMom (error f) [1,0,0,0,0,1] + ((17:ℝ)/30) * integralMom (error f) [1,0,0,0,1] + ((-2:ℝ)/315) * integralMom (error f) [1,0,0,0,2] + ((79:ℝ)/36) * integralMom (error f) [1,0,0,1] + ((259:ℝ)/180) * integralMom (error f) [1,0,0,1,1] + ((-83:ℝ)/90) * integralMom (error f) [1,0,0,2] + ((-8:ℝ)/15) * integralMom (error f) [1,0,0,3] + ((-233:ℝ)/504) * integralMom (error f) [1,0,1,2] + ((259:ℝ)/270) * integralMom (error f) [2,0,0,0,1] + ((1:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] + ((-46:ℝ)/15) * integralMom (error (error f)) [0,0,0,0,2] + ((409:ℝ)/30) * integralMom (error (error f)) [0,0,0,2] + ((-56:ℝ)/15) * integralMom (error (error f)) [0,0,0,3] + ((-2401:ℝ)/360) * integralMom (error (error f)) [0,0,1,2] + ((395:ℝ)/36) * integralMom (side (error f)) [0,1,0,0] + ((152:ℝ)/45) * integralMom (side (error f)) [0,1,0,0,0] + ((863:ℝ)/540) * integralMom (side (error f)) [0,1,0,0,0,0] + ((103:ℝ)/30) * integralMom (side (error f)) [0,1,0,2] + ((-115:ℝ)/12) * integralMom (side (error f)) [1,1,0,0] + ((-7:ℝ)/54) * integralMom (side (error f)) [1,1,0,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,0,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((2:ℝ)/7) * integralMom (error f) [1,0,0,0,2] + ((3:ℝ)/7) * integralMom (error f) [1,0,0,1,1] + ((2:ℝ)/7) * integralMom (error f) [2,0,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,0,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,1,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,1,0,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,0,1,0] = integralMom (error f) [1,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,1,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0] = integralMom (side (error f)) [0,1,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,0,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,1,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,1,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,0,0,3] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [1,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,2] = integralMom (side (error f)) [0,1,0,2] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,2] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,2]
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((-863:ℝ)/3780) * row0 + ((1813:ℝ)/540) * row1 + ((-1:ℝ)/6) * row2 + ((-76:ℝ)/135) * row3 + ((46:ℝ)/105) * row4 + ((1:ℝ)/27) * row5 + ((-79:ℝ)/36) * row6 + ((-409:ℝ)/180) * row7 + ((115:ℝ)/36) * row8 + ((8:ℝ)/15) * row9 + ((343:ℝ)/360) * row10 + ((-103:ℝ)/210) * row11

#print axioms third_block_09
end
end EHReflect.Moments
