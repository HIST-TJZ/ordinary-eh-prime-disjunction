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

theorem third_block_10 : ((-49:ℝ)/90) * integralMom (error f) [0,0,0,2] + ((-2:ℝ)/45) * integralMom (error f) [0,0,0,3] + ((-31:ℝ)/45) * integralMom (error f) [0,0,1,1] + ((-13:ℝ)/168) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)/2) * integralMom (error f) [1,0,0] + ((-18:ℝ)/5) * integralMom (error f) [1,0,0,1] + ((-163:ℝ)/126) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)/15) * integralMom (error f) [1,0,0,3] + ((773:ℝ)/630) * integralMom (error f) [1,0,1,2] + ((-4:ℝ)) * integralMom (error f) [1,0,2] + ((2:ℝ)/15) * integralMom (error f) [1,0,4] + ((157:ℝ)/18) * integralMom (error f) [1,1] + ((-3:ℝ)/20) * integralMom (error f) [1,1,1] + ((13:ℝ)/168) * integralMom (error f) [1,1,1,1] + ((181:ℝ)/30) * integralMom (error f) [1,1,2] + ((-37:ℝ)/9) * integralMom (error f) [1,2] + ((-4:ℝ)/135) * integralMom (error f) [2,0,2] + ((-37:ℝ)/9) * integralMom (error f) [2,1] + ((1633:ℝ)/540) * integralMom (error f) [2,1,1] + ((49:ℝ)/18) * integralMom (error (error f)) [0,0,2] + ((4:ℝ)/15) * integralMom (error (error f)) [0,0,3] + ((31:ℝ)/9) * integralMom (error (error f)) [0,1,1] + ((13:ℝ)/24) * integralMom (error (error f)) [0,1,1,1] + ((3:ℝ)/2) * integralMom (side (error f)) [0,1] + ((247:ℝ)/6) * integralMom (side (error f)) [0,1,1] + ((-139:ℝ)/12) * integralMom (side (error f)) [1,1,0] + ((163:ℝ)/36) * integralMom (side (error f)) [1,1,0,1] + ((7:ℝ)/30) * integralMom (side (error f)) [1,3,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,0,1,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,1,0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0,1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0,1] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,1,1,0] = integralMom (error f) [1,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,3] + ((1:ℝ)/6) * integralMom (error f) [1,1,2] + ((1:ℝ)/3) * integralMom (error f) [2,0,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((-5:ℝ)) * integralMom (error (error f)) [0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,2] + ((-5:ℝ)/2) * integralMom (side (error f)) [1,1,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [0,0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,0,3] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/2) * integralMom (error f) [1,0,0,3] + ((1:ℝ)/2) * integralMom (error f) [1,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,0,4] + ((-7:ℝ)/4) * integralMom (side (error f)) [1,3,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [0] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,2,1] = integralMom (error f) [1,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,3,0] = integralMom (error f) [1,0,0,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [1,1] + ((1:ℝ)/2) * integralMom (error f) [1,2] + ((1:ℝ)/2) * integralMom (error f) [2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [1,0,0] + ((-1:ℝ)) * integralMom (error f) [1,1] + ((-3:ℝ)) * integralMom (side (error f)) [0,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0] = integralMom (side (error f)) [0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 []
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((2:ℝ)/3) * integralMom (error f) [1,1,2] + ((1:ℝ)/3) * integralMom (error f) [2,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,2,1] = integralMom (error f) [1,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((-5:ℝ)) * integralMom (error (error f)) [0,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [1,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1] + ((-5:ℝ)) * integralMom (side (error f)) [0,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1] = integralMom (side (error f)) [0,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1]
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [0,0,1,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1,1] + ((-7:ℝ)) * integralMom (error (error f)) [0,1,1,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((-163:ℝ)/126) * row0 + ((-4:ℝ)/45) * row1 + ((-49:ℝ)/90) * row2 + ((139:ℝ)/30) * row3 + ((-2:ℝ)/45) * row4 + ((-2:ℝ)/15) * row5 + ((-74:ℝ)/9) * row6 + ((-1:ℝ)/2) * row7 + ((1633:ℝ)/180) * row8 + ((-31:ℝ)/45) * row9 + ((-247:ℝ)/30) * row10 + ((-13:ℝ)/168) * row11

#print axioms third_block_10
end
end EHReflect.Moments
