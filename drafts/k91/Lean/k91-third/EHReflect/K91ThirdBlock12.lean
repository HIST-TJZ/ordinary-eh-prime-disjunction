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

theorem third_block_12 : ((5:ℝ)/72) * integralMom (error f) [0,0,0,0,0,1] + ((2:ℝ)/3) * integralMom (error f) [0,0,0,0,1] + ((-1:ℝ)/21) * integralMom (error f) [0,0,0,0,1,1] + ((43:ℝ)/6) * integralMom (error f) [0,0,0,1] + ((-137:ℝ)/60) * integralMom (error f) [0,0,0,1,1] + ((463:ℝ)/630) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/2) * integralMom (error f) [0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0] + ((43:ℝ)/6) * integralMom (error f) [1,0,0,0] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,0] + ((5:ℝ)/72) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)/21) * integralMom (error f) [1,0,0,0,0,1] + ((-137:ℝ)/60) * integralMom (error f) [1,0,0,0,1] + ((463:ℝ)/630) * integralMom (error f) [1,0,0,0,2] + ((139:ℝ)/18) * integralMom (error f) [2,0] + ((-9:ℝ)/8) * integralMom (error f) [2,0,0] + ((43:ℝ)/9) * integralMom (error f) [2,0,0,0] + ((-83:ℝ)/60) * integralMom (error f) [2,0,0,0,0] + ((-433:ℝ)/315) * integralMom (error f) [2,0,0,0,1] + ((124:ℝ)/45) * integralMom (error f) [2,0,0,1] + ((-317:ℝ)/60) * integralMom (error f) [2,0,1] + ((-157:ℝ)/72) * integralMom (error f) [2,1] + ((-157:ℝ)/24) * integralMom (error f) [3,0] + ((-317:ℝ)/40) * integralMom (error f) [3,0,0] + ((-55:ℝ)/18) * integralMom (error f) [3,0,0,0] + ((-3:ℝ)/2) * integralMom (error (error f)) [1,0] + ((-86:ℝ)/3) * integralMom (error (error f)) [1,0,0] + ((-10:ℝ)/3) * integralMom (error (error f)) [1,0,0,0] + ((-5:ℝ)/12) * integralMom (error (error f)) [1,0,0,0,0] + ((1:ℝ)/3) * integralMom (error (error f)) [1,0,0,0,1] + ((137:ℝ)/10) * integralMom (error (error f)) [1,0,0,1] + ((-463:ℝ)/90) * integralMom (error (error f)) [1,0,0,2] + ((112:ℝ)/15) * integralMom (side (error f)) [0,2,0,0] + ((463:ℝ)/90) * integralMom (side (error f)) [1,2,0,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error f) [2,0] + ((1:ℝ)/4) * integralMom (error f) [2,1] + ((3:ℝ)/4) * integralMom (error f) [3,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((1:ℝ)/2) * integralMom (error f) [0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0] + ((-3:ℝ)/2) * integralMom (error (error f)) [1,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0] = integralMom (error f) [0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error f) [2,0,0] + ((2:ℝ)/5) * integralMom (error f) [2,0,1] + ((3:ℝ)/5) * integralMom (error f) [3,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,1,0] = integralMom (error f) [2,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0] + ((-2:ℝ)) * integralMom (error (error f)) [1,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0] = integralMom (error f) [0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error f) [2,0,0,0] + ((1:ℝ)/2) * integralMom (error f) [2,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [3,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,1,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (error f) [2,1,0,0] = integralMom (error f) [2,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0] + ((-5:ℝ)/2) * integralMom (error (error f)) [1,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0] = integralMom (error f) [0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,0,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0,0] + ((-3:ℝ)) * integralMom (error (error f)) [1,0,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0,0] = integralMom (error f) [0,0,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,0,1] = integralMom (error f) [0,0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row8 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1,1] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-3:ℝ)) * integralMom (error (error f)) [1,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,1] = integralMom (error f) [0,0,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [2,0,0,1] + ((-6:ℝ)) * integralMom (side (error f)) [0,2,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,0,0,0] = integralMom (side (error f)) [0,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,0,0,0] := secondDistinct_tail_perm91 hf hs 2 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 0 [0,0]
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)/2) * integralMom (error f) [0,0,0,1,2] + ((1:ℝ)/2) * integralMom (error f) [1,0,0,0,2] + ((-1:ℝ)) * integralMom (error f) [2,0,0,2] + ((-7:ℝ)/2) * integralMom (error (error f)) [1,0,0,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,2] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,1,0,0,2] = integralMom (error f) [0,0,0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [2,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [2,0,0,2] + ((-7:ℝ)/2) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 2 [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [2,0,0,1,0] = integralMom (error f) [2,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 2 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0,0] = integralMom (side (error f)) [1,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0,0]
    simp only [p0,p1] at hv
    linarith only [hv]
  linear_combination ((-157:ℝ)/18) * row0 + ((1:ℝ)) * row1 + ((-317:ℝ)/24) * row2 + ((43:ℝ)/3) * row3 + ((-55:ℝ)/9) * row4 + ((4:ℝ)/3) * row5 + ((5:ℝ)/36) * row6 + ((-2:ℝ)/21) * row7 + ((-137:ℝ)/30) * row8 + ((-56:ℝ)/45) * row9 + ((463:ℝ)/315) * row10 + ((-463:ℝ)/315) * row11

#print axioms third_block_12
end
end EHReflect.Moments
