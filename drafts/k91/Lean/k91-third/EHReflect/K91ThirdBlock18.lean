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

theorem third_block_18 : ((-53:ℝ)/45) * integralMom (error (error f)) [2,2] + ((53:ℝ)/90) * integralMom (error (error f)) [2,3] + ((-151:ℝ)/6) * integralMom (error (error f)) [3] + ((3:ℝ)/4) * integralMom (error (error f)) [3,0] + ((3:ℝ)/10) * integralMom (error (error f)) [3,0,0] + ((-1:ℝ)/10) * integralMom (error (error f)) [3,0,1] + ((-17:ℝ)/60) * integralMom (error (error f)) [3,1] + ((19:ℝ)/30) * integralMom (error (error f)) [3,2] + ((157:ℝ)/6) * integralMom (error (error f)) [4] + ((-1:ℝ)/5) * integralMom (error (error f)) [4,0,0] + ((-1:ℝ)/90) * integralMom (error (error f)) [4,1] + ((-1:ℝ)/2) * integralMom (error (error f)) [5,0] + ((-1:ℝ)) * integralMom (error (error f)) [6] + ((7:ℝ)/12) * integralMom (side (error f)) [0,0,0,0,0,0] + ((-7:ℝ)/18) * integralMom (side (error f)) [0,0,0,0,0,1] + ((-91:ℝ)/30) * integralMom (side (error f)) [0,0,0,0,1] + ((91:ℝ)/90) * integralMom (side (error f)) [0,0,0,0,2] + ((91:ℝ)/90) * integralMom (side (error f)) [0,0,0,1,1] + ((-35:ℝ)/6) * integralMom (side (error f)) [0,0,1,1] + ((35:ℝ)/9) * integralMom (side (error f)) [0,0,1,2] + ((-43:ℝ)/3) * integralMom (side (error f)) [0,1,0] + ((-7:ℝ)/36) * integralMom (side (error f)) [0,1,0,0,0,0] + ((91:ℝ)/90) * integralMom (side (error f)) [0,1,0,0,1] + ((43:ℝ)/12) * integralMom (side (error f)) [0,1,1] + ((35:ℝ)/18) * integralMom (side (error f)) [0,1,1,1] + ((43:ℝ)/6) * integralMom (side (error f)) [0,2,0] + ((43:ℝ)/12) * integralMom (side (error f)) [1,1,0] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (error (error f)) [2,2] + ((1:ℝ)/2) * integralMom (error (error f)) [2,3] + ((1:ℝ)/2) * integralMom (error (error f)) [3,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[2,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error (error f)) [3] + ((1:ℝ)) * integralMom (error (error f)) [4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (error (error f)) [3,0] + ((1:ℝ)/5) * integralMom (error (error f)) [3,1] + ((4:ℝ)/5) * integralMom (error (error f)) [4,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error (error f)) [3,0,0] + ((1:ℝ)/3) * integralMom (error (error f)) [3,0,1] + ((2:ℝ)/3) * integralMom (error (error f)) [4,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error (error f)) [3,1,0] = integralMom (error (error f)) [3,0,1] := by
      exact secondSame_perm91 hf hs 3 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (error (error f)) [3,1] + ((1:ℝ)/3) * integralMom (error (error f)) [3,2] + ((2:ℝ)/3) * integralMom (error (error f)) [4,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[3,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error (error f)) [4] + ((1:ℝ)) * integralMom (error (error f)) [5] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (error (error f)) [4,0] + ((1:ℝ)/6) * integralMom (error (error f)) [4,1] + ((5:ℝ)/6) * integralMom (error (error f)) [5,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[4,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error (error f)) [5] + ((1:ℝ)) * integralMom (error (error f)) [6] = 0 := by
    have hv := generalized_moment_mass hf.error_all.error_all (w:=[5]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,0,0] + ((2:ℝ)/3) * integralMom (side (error f)) [0,0,0,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,0,0,1,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [0,0,0,1,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p2 : integralMom (side (error f)) [0,0,1,0,0,0] = integralMom (side (error f)) [0,0,0,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p3 : integralMom (side (error f)) [1,0,0,0,0,0] = integralMom (side (error f)) [0,1,0,0,0,0] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,0,0] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,0,0]
    simp only [p0,p1,p2,p3] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,0,0,0,2] + ((1:ℝ)/3) * integralMom (side (error f)) [0,0,0,1,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,0,0,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,0,0,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,1,0,1] = integralMom (side (error f)) [0,0,0,1,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [1,0,0,0,1] = integralMom (side (error f)) [0,1,0,0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (side (error f)) [0,0,1,1] + ((2:ℝ)/3) * integralMom (side (error f)) [0,0,1,2] + ((1:ℝ)/3) * integralMom (side (error f)) [0,1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,0,2,1] = integralMom (side (error f)) [0,0,1,2] := by
      exact secondDistinct_tail_perm91 hf hs 0 0 (by decide)
    have p1 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,0] + ((1:ℝ)/4) * integralMom (side (error f)) [0,1,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,2,0] + ((1:ℝ)/4) * integralMom (side (error f)) [1,1,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((53:ℝ)/45) * row0 + ((151:ℝ)/6) * row1 + ((-3:ℝ)/4) * row2 + ((-3:ℝ)/10) * row3 + ((2:ℝ)/15) * row4 + ((-1:ℝ)) * row5 + ((-3:ℝ)/5) * row6 + ((-1:ℝ)) * row7 + ((-7:ℝ)/12) * row8 + ((91:ℝ)/30) * row9 + ((35:ℝ)/6) * row10 + ((43:ℝ)/3) * row11

#print axioms third_block_18
end
end EHReflect.Moments
