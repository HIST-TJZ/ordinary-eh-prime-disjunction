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

theorem third_block_13 : ((-23:ℝ)/180) * integralMom (error f) [0,0,1,1] + ((403:ℝ)/840) * integralMom (error f) [0,0,1,1,1] + ((169:ℝ)/126) * integralMom (error f) [0,1,1,2] + ((-23:ℝ)/180) * integralMom (error f) [1,0,0,1] + ((403:ℝ)/840) * integralMom (error f) [1,0,0,1,1] + ((169:ℝ)/126) * integralMom (error f) [1,0,1,2] + ((9:ℝ)/8) * integralMom (error f) [2,0,0] + ((-439:ℝ)/90) * integralMom (error f) [2,0,0,0] + ((1793:ℝ)/1890) * integralMom (error f) [2,0,0,0,1] + ((-103:ℝ)/90) * integralMom (error f) [2,0,0,1] + ((77:ℝ)/15) * integralMom (error f) [2,0,1] + ((4:ℝ)/135) * integralMom (error f) [2,0,2] + ((151:ℝ)/24) * integralMom (error f) [2,1] + ((-1633:ℝ)/540) * integralMom (error f) [2,1,1] + ((-8413:ℝ)/3780) * integralMom (error f) [2,1,2] + ((-157:ℝ)/30) * integralMom (error f) [2,2] + ((17:ℝ)/15) * integralMom (error f) [2,3] + ((-89:ℝ)/20) * integralMom (error f) [3,1] + ((149:ℝ)/84) * integralMom (error f) [3,1,1] + ((17:ℝ)/15) * integralMom (error f) [3,2] + ((23:ℝ)/36) * integralMom (error (error f)) [1,0,1] + ((-403:ℝ)/120) * integralMom (error (error f)) [1,0,1,1] + ((-169:ℝ)/18) * integralMom (error (error f)) [1,1,2] + ((-9:ℝ)/2) * integralMom (side (error f)) [0,2] + ((439:ℝ)/18) * integralMom (side (error f)) [0,2,0] + ((-1793:ℝ)/270) * integralMom (side (error f)) [0,2,0,1] + ((301:ℝ)/45) * integralMom (side (error f)) [0,2,1] + ((4:ℝ)/45) * integralMom (side (error f)) [1,2,0] + ((-7213:ℝ)/1080) * integralMom (side (error f)) [1,2,1] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1] + ((-5:ℝ)/2) * integralMom (error (error f)) [1,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1] = integralMom (error f) [0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)) * integralMom (error f) [2,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,2,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0,0] = integralMom (side (error f)) [0,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,0,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)/2) * integralMom (error f) [0,0,1,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,1,1] = integralMom (error f) [0,0,1,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,2,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0,0] = integralMom (error f) [2,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,0,0,1] = integralMom (side (error f)) [0,2,0,1] := by
      calc
        _ = integralMom (side (error f)) [2,0,0,1] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0] = integralMom (side (error f)) [1,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [2,1] + ((2:ℝ)/5) * integralMom (error f) [2,2] + ((3:ℝ)/5) * integralMom (error f) [3,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [2,0,0] + ((-1:ℝ)) * integralMom (error f) [2,1] + ((-4:ℝ)) * integralMom (side (error f)) [0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0] = integralMom (side (error f)) [0,2] := by
      calc
        _ = integralMom (side (error f)) [2,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 []
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [2,1,1] + ((4:ℝ)/7) * integralMom (error f) [2,1,2] + ((3:ℝ)/7) * integralMom (error f) [3,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,2,1] = integralMom (error f) [2,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,1,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,2,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,0,1] = integralMom (side (error f)) [0,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,0,1] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)/2) * integralMom (error f) [0,1,1,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,1,2] + ((-1:ℝ)) * integralMom (error f) [2,1,2] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [2,0,1,1] + ((-1:ℝ)) * integralMom (error f) [2,1,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0,1] = integralMom (error f) [2,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (error f) [2,1,1,0] = integralMom (error f) [2,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p2 : integralMom (side (error f)) [2,1,1] = integralMom (side (error f)) [1,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,1,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [1]
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [2,2] + ((1:ℝ)/2) * integralMom (error f) [2,3] + ((1:ℝ)/2) * integralMom (error f) [3,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-23:ℝ)/90) * row0 + ((-439:ℝ)/90) * row1 + ((403:ℝ)/420) * row2 + ((1793:ℝ)/1890) * row3 + ((-4:ℝ)/135) * row4 + ((-89:ℝ)/12) * row5 + ((9:ℝ)/8) * row6 + ((149:ℝ)/36) * row7 + ((-301:ℝ)/270) * row8 + ((169:ℝ)/63) * row9 + ((7213:ℝ)/3780) * row10 + ((34:ℝ)/15) * row11

#print axioms third_block_13
end
end EHReflect.Moments
