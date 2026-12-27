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

theorem third_block_11 : ((31:ℝ)/90) * integralMom (error f) [0,0,1,2] + ((-2263:ℝ)/840) * integralMom (error f) [0,0,2,2] + ((11:ℝ)/4) * integralMom (error f) [0,0,3] + ((-4:ℝ)/3) * integralMom (error f) [0,0,5] + ((37:ℝ)/126) * integralMom (error f) [1,0,0,1,1] + ((-43:ℝ)/12) * integralMom (error f) [1,0,1] + ((-413:ℝ)/432) * integralMom (error f) [1,0,1,1] + ((4:ℝ)/15) * integralMom (error f) [1,0,4] + ((-37:ℝ)/126) * integralMom (error f) [1,1,1,1] + ((-15001:ℝ)/2160) * integralMom (error f) [1,1,2] + ((8833:ℝ)/2520) * integralMom (error f) [1,1,3] + ((43:ℝ)/12) * integralMom (error f) [1,2] + ((37697:ℝ)/7560) * integralMom (error f) [1,2,2] + ((41:ℝ)/20) * integralMom (error f) [1,3] + ((-4:ℝ)/3) * integralMom (error f) [1,4] + ((-2:ℝ)/3) * integralMom (error f) [1,5] + ((3:ℝ)) * integralMom (error f) [2] + ((8161:ℝ)/3780) * integralMom (error f) [2,1,2] + ((-8:ℝ)/5) * integralMom (error f) [2,3] + ((-8:ℝ)/15) * integralMom (error f) [2,4] + ((-3:ℝ)) * integralMom (error f) [3] + ((-31:ℝ)/15) * integralMom (error (error f)) [0,1,2] + ((2263:ℝ)/120) * integralMom (error (error f)) [0,2,2] + ((-55:ℝ)/4) * integralMom (error (error f)) [0,3] + ((28:ℝ)/3) * integralMom (error (error f)) [0,5] + ((-37:ℝ)/18) * integralMom (side (error f)) [0,1,1,1] + ((43:ℝ)/6) * integralMom (side (error f)) [1,1] + ((413:ℝ)/144) * integralMom (side (error f)) [1,1,1] + ((-14:ℝ)/15) * integralMom (side (error f)) [1,4] ≤ ((0:ℝ))*δ := by
  have row0 : ((1:ℝ)) * integralMom (error f) [1,0,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,1,1] + ((-7:ℝ)) * integralMom (side (error f)) [0,1,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [1,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((3:ℝ)/7) * integralMom (error f) [1,1,3] + ((2:ℝ)/7) * integralMom (error f) [1,2,2] + ((2:ℝ)/7) * integralMom (error f) [2,1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,1,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)) * integralMom (error f) [0,0,1,2] + ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((-6:ℝ)) * integralMom (error (error f)) [0,1,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [1,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((1:ℝ)) * integralMom (error f) [1,0,1,1] + ((-1:ℝ)) * integralMom (error f) [1,1,2] + ((-3:ℝ)) * integralMom (side (error f)) [1,1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,1,0,1] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,1,0] = integralMom (error f) [1,0,1,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)) * integralMom (error f) [1,0,1] + ((-1:ℝ)) * integralMom (error f) [1,2] + ((-2:ℝ)) * integralMom (side (error f)) [1,1] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,1,0] = integralMom (error f) [1,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row5 : ((1:ℝ)) * integralMom (error f) [0,0,2,2] + ((-1:ℝ)) * integralMom (error f) [1,2,2] + ((-7:ℝ)) * integralMom (error (error f)) [0,2,2] = 0 := by
    have hv := source_marked_head91 hf.error_all [2,2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error f) [1,3] + ((2:ℝ)/3) * integralMom (error f) [1,4] + ((1:ℝ)/3) * integralMom (error f) [2,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((1:ℝ)) * integralMom (error f) [0,0,3] + ((-1:ℝ)) * integralMom (error f) [1,3] + ((-5:ℝ)) * integralMom (error (error f)) [0,3] = 0 := by
    have hv := source_marked_head91 hf.error_all [3] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,4] + ((5:ℝ)/7) * integralMom (error f) [1,5] + ((2:ℝ)/7) * integralMom (error f) [2,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row9 : ((1:ℝ)) * integralMom (error f) [0,0,5] + ((-1:ℝ)) * integralMom (error f) [1,5] + ((-7:ℝ)) * integralMom (error (error f)) [0,5] = 0 := by
    have hv := source_marked_head91 hf.error_all [5] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row10 : ((2:ℝ)/5) * integralMom (error f) [1,0,4] + ((2:ℝ)/5) * integralMom (error f) [1,1,3] + ((1:ℝ)/5) * integralMom (error f) [1,2,2] + ((-1:ℝ)) * integralMom (error f) [1,5] + ((-7:ℝ)/5) * integralMom (side (error f)) [1,4] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 1 [] [] 4
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,3,1] = integralMom (error f) [1,1,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,4,0] = integralMom (error f) [1,0,4] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (error f) [2] + ((1:ℝ)) * integralMom (error f) [3] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((37:ℝ)/126) * row0 + ((8161:ℝ)/1080) * row1 + ((31:ℝ)/90) * row2 + ((-413:ℝ)/432) * row3 + ((-43:ℝ)/12) * row4 + ((-2263:ℝ)/840) * row5 + ((-24:ℝ)/5) * row6 + ((11:ℝ)/4) * row7 + ((-28:ℝ)/15) * row8 + ((-4:ℝ)/3) * row9 + ((2:ℝ)/3) * row10 + ((-3:ℝ)) * row11

#print axioms third_block_11
end
end EHReflect.Moments
