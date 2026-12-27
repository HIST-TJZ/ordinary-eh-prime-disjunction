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

theorem third_block_14 : ((21:ℝ)/20) * integralMom (error f) [0,0,0,0,2] + ((-83:ℝ)/30) * integralMom (error f) [0,0,0,2] + ((-103:ℝ)/135) * integralMom (error f) [0,0,1,2] + ((-2:ℝ)/5) * integralMom (error f) [0,1,4] + ((-175:ℝ)/18) * integralMom (error f) [0,2] + ((21:ℝ)/20) * integralMom (error f) [1,0,0,0,1] + ((-83:ℝ)/30) * integralMom (error f) [1,0,0,1] + ((-103:ℝ)/135) * integralMom (error f) [1,0,1,1] + ((-2:ℝ)/5) * integralMom (error f) [1,0,4] + ((-175:ℝ)/18) * integralMom (error f) [1,1] + ((-175:ℝ)/18) * integralMom (error f) [2,0] + ((-83:ℝ)/30) * integralMom (error f) [2,0,0,0] + ((21:ℝ)/20) * integralMom (error f) [2,0,0,0,0] + ((-103:ℝ)/135) * integralMom (error f) [2,0,0,1] + ((7:ℝ)/15) * integralMom (error f) [2,3] + ((8:ℝ)/15) * integralMom (error f) [2,4] + ((3:ℝ)) * integralMom (error f) [3] + ((157:ℝ)/24) * integralMom (error f) [3,0] + ((83:ℝ)/10) * integralMom (error f) [3,0,0] + ((55:ℝ)/18) * integralMom (error f) [3,0,0,0] + ((8:ℝ)/15) * integralMom (error f) [3,0,0,0,0] + ((-149:ℝ)/84) * integralMom (error f) [3,0,0,1] + ((-13:ℝ)/15) * integralMom (error f) [3,0,1] + ((-1:ℝ)/15) * integralMom (error f) [3,0,2] + ((-157:ℝ)/120) * integralMom (error f) [3,1] + ((-1:ℝ)/5) * integralMom (error f) [3,3] + ((157:ℝ)/6) * integralMom (error f) [4] + ((-157:ℝ)/30) * integralMom (error f) [4,0] + ((-61:ℝ)/35) * integralMom (error f) [4,0,0,0] + ((14:ℝ)/5) * integralMom (error (error f)) [1,4] + ((175:ℝ)/6) * integralMom (error (error f)) [2] + ((83:ℝ)/6) * integralMom (error (error f)) [2,0,0] + ((-63:ℝ)/10) * integralMom (error (error f)) [2,0,0,0] + ((206:ℝ)/45) * integralMom (error (error f)) [2,0,1] + ((-284:ℝ)/15) * integralMom (side (error f)) [0,3,0] + ((-56:ℝ)/15) * integralMom (side (error f)) [0,3,0,0] + ((-7:ℝ)/30) * integralMom (side (error f)) [1,3,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error f) [2,3] + ((4:ℝ)/7) * integralMom (error f) [2,4] + ((3:ℝ)/7) * integralMom (error f) [3,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)/2) * integralMom (error f) [0,1,4] + ((1:ℝ)/2) * integralMom (error f) [1,0,4] + ((-1:ℝ)) * integralMom (error f) [2,4] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,4] = 0 := by
    have hv := source_marked_head91 hf.error_all [4] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error f) [3] + ((1:ℝ)) * integralMom (error f) [4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)/3) * integralMom (error f) [0,2] + ((1:ℝ)/3) * integralMom (error f) [1,1] + ((1:ℝ)/3) * integralMom (error f) [2,0] + ((-1:ℝ)) * integralMom (error f) [3] + ((-1:ℝ)) * integralMom (error (error f)) [2] = 0 := by
    have hv := source_marked_head91 hf.error_all [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error f) [3,0] + ((1:ℝ)/5) * integralMom (error f) [3,1] + ((4:ℝ)/5) * integralMom (error f) [4,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/3) * integralMom (error f) [0,0,0,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0] + ((-5:ℝ)/3) * integralMom (error (error f)) [2,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,0] = integralMom (error f) [0,0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [3,0,0,0] + ((3:ℝ)/7) * integralMom (error f) [3,0,0,1] + ((4:ℝ)/7) * integralMom (error f) [4,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[3,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,0,1,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (error f) [3,1,0,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)/3) * integralMom (error f) [0,0,0,0,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0,0] + ((-2:ℝ)) * integralMom (error (error f)) [2,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,0,0] = integralMom (error f) [0,0,0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)) * integralMom (error f) [3,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,0,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,3,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [3,0,0,0] = integralMom (side (error f)) [0,3,0,0] := by
      calc
        _ = integralMom (side (error f)) [3,0,0,0] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)/3) * integralMom (error f) [0,0,1,2] + ((1:ℝ)/3) * integralMom (error f) [1,0,1,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,1] + ((-1:ℝ)) * integralMom (error f) [3,0,1] + ((-2:ℝ)) * integralMom (error (error f)) [2,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,1] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0,1] = integralMom (error f) [0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [1,1,0,1] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [3,0,0,0] + ((-1:ℝ)) * integralMom (error f) [3,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [3,0,0] = integralMom (side (error f)) [0,3,0] := by
      calc
        _ = integralMom (side (error f)) [3,0,0] := secondDistinct_tail_perm91 hf hs 3 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 0 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [3,0,0,1] + ((-1:ℝ)) * integralMom (error f) [3,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 3 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [3,0,1,0] = integralMom (error f) [3,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 3 (by decide)
    have p1 : integralMom (side (error f)) [3,1,0] = integralMom (side (error f)) [1,3,0] := by
      calc
        _ = integralMom (side (error f)) [3,1,0] := secondDistinct_tail_perm91 hf hs 3 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 3 1 [0]
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((-7:ℝ)/15) * row0 + ((-4:ℝ)/5) * row1 + ((157:ℝ)/6) * row2 + ((-175:ℝ)/6) * row3 + ((-157:ℝ)/24) * row4 + ((-83:ℝ)/10) * row5 + ((-61:ℝ)/20) * row6 + ((63:ℝ)/20) * row7 + ((8:ℝ)/15) * row8 + ((-103:ℝ)/45) * row9 + ((142:ℝ)/45) * row10 + ((1:ℝ)/15) * row11

#print axioms third_block_14
end
end EHReflect.Moments
