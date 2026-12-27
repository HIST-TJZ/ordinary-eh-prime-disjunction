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

theorem third_block_19 : ((-7:ℝ)/9) * integralMom (side (error f)) [0,1,0,0,0] + ((7:ℝ)/18) * integralMom (side (error f)) [0,1,0,0,1] + ((-175:ℝ)/9) * integralMom (side (error f)) [0,1,1] + ((70:ℝ)/9) * integralMom (side (error f)) [0,1,2] + ((86:ℝ)/3) * integralMom (side (error f)) [0,2] + ((-284:ℝ)/9) * integralMom (side (error f)) [0,2,0] + ((-112:ℝ)/15) * integralMom (side (error f)) [0,2,0,0] + ((7:ℝ)/27) * integralMom (side (error f)) [0,2,0,0,0] + ((112:ℝ)/45) * integralMom (side (error f)) [0,2,0,1] + ((-301:ℝ)/45) * integralMom (side (error f)) [0,2,1] + ((187:ℝ)/27) * integralMom (side (error f)) [0,2,2] + ((-57:ℝ)/2) * integralMom (side (error f)) [0,3] + ((284:ℝ)/15) * integralMom (side (error f)) [0,3,0] + ((56:ℝ)/15) * integralMom (side (error f)) [0,3,0,0] + ((187:ℝ)/18) * integralMom (side (error f)) [0,3,1] + ((14:ℝ)/3) * integralMom (side (error f)) [0,5] + ((-43:ℝ)/6) * integralMom (side (error f)) [1,1] + ((8:ℝ)) * integralMom (side (error f)) [1,1,0] + ((115:ℝ)/12) * integralMom (side (error f)) [1,1,0,0] + ((7:ℝ)/54) * integralMom (side (error f)) [1,1,0,0,0] + ((-115:ℝ)/36) * integralMom (side (error f)) [1,1,0,1] + ((-413:ℝ)/144) * integralMom (side (error f)) [1,1,1] + ((3713:ℝ)/2160) * integralMom (side (error f)) [1,1,2] + ((-4:ℝ)/45) * integralMom (side (error f)) [1,2,0] + ((-463:ℝ)/90) * integralMom (side (error f)) [1,2,0,0] + ((7453:ℝ)/1080) * integralMom (side (error f)) [1,2,1] + ((7:ℝ)/5) * integralMom (side (error f)) [1,3] + ((14:ℝ)/15) * integralMom (side (error f)) [1,4] ≤ ((0:ℝ))*δ := by
  have row0 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,0,0,0] + ((1:ℝ)/2) * integralMom (side (error f)) [0,1,0,0,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,0,0,0] + ((1:ℝ)/6) * integralMom (side (error f)) [1,1,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,1,0,1,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    have p1 : integralMom (side (error f)) [0,1,1,0,0] = integralMom (side (error f)) [0,1,0,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (side (error f)) [0,1,1] + ((2:ℝ)/5) * integralMom (side (error f)) [0,1,2] + ((2:ℝ)/5) * integralMom (side (error f)) [0,2,1] + ((1:ℝ)/5) * integralMom (side (error f)) [1,1,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((-1:ℝ)) * integralMom (side (error f)) [0,2] + ((3:ℝ)/4) * integralMom (side (error f)) [0,3] + ((1:ℝ)/4) * integralMom (side (error f)) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,0] + ((1:ℝ)/5) * integralMom (side (error f)) [0,2,1] + ((3:ℝ)/5) * integralMom (side (error f)) [0,3,0] + ((1:ℝ)/5) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,0,0] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,0,1] + ((1:ℝ)/2) * integralMom (side (error f)) [0,3,0,0] + ((1:ℝ)/6) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [0,2,1,0] = integralMom (side (error f)) [0,2,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 0 2 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (side (error f)) [0,2,1] + ((1:ℝ)/3) * integralMom (side (error f)) [0,2,2] + ((1:ℝ)/2) * integralMom (side (error f)) [0,3,1] + ((1:ℝ)/6) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,2,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((-1:ℝ)) * integralMom (side (error f)) [0,3] + ((4:ℝ)/5) * integralMom (side (error f)) [0,4] + ((1:ℝ)/5) * integralMom (side (error f)) [1,3] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,3]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (side (error f)) [0,4] + ((5:ℝ)/6) * integralMom (side (error f)) [0,5] + ((1:ℝ)/6) * integralMom (side (error f)) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (side (error f)) [1,1] + ((1:ℝ)) * integralMom (side (error f)) [1,2] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1] = integralMom (side (error f)) [1,2] := by
      calc
        _ = integralMom (side (error f)) [2,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 []
    simp only [p0] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,0] + ((1:ℝ)/5) * integralMom (side (error f)) [1,1,1] + ((4:ℝ)/5) * integralMom (side (error f)) [1,2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1,0] = integralMom (side (error f)) [1,2,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0]
    simp only [p0] at hv
    linarith only [hv]
  have row10 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,0,0] + ((1:ℝ)/3) * integralMom (side (error f)) [1,1,0,1] + ((2:ℝ)/3) * integralMom (side (error f)) [1,2,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,1,1,0] = integralMom (side (error f)) [1,1,0,1] := by
      exact secondDistinct_tail_perm91 hf hs 1 1 (by decide)
    have p1 : integralMom (side (error f)) [2,1,0,0] = integralMom (side (error f)) [1,2,0,0] := by
      calc
        _ = integralMom (side (error f)) [2,1,0,0] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [0,0]
    simp only [p0,p1] at hv
    linarith only [hv]
  have row11 : ((-1:ℝ)) * integralMom (side (error f)) [1,1,1] + ((1:ℝ)/3) * integralMom (side (error f)) [1,1,2] + ((2:ℝ)/3) * integralMom (side (error f)) [1,2,1] = 0 := by
    have hv := generalized_moment_mass hf.error_all.side_all91 (w:=[1,1,1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [2,1,1] = integralMom (side (error f)) [1,2,1] := by
      calc
        _ = integralMom (side (error f)) [2,1,1] := secondDistinct_tail_perm91 hf hs 2 1 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 2 1 [1]
    simp only [p0] at hv
    linarith only [hv]
  linear_combination ((7:ℝ)/9) * row0 + ((175:ℝ)/9) * row1 + ((-86:ℝ)/3) * row2 + ((284:ℝ)/9) * row3 + ((112:ℝ)/15) * row4 + ((187:ℝ)/9) * row5 + ((7:ℝ)) * row6 + ((28:ℝ)/5) * row7 + ((43:ℝ)/6) * row8 + ((-8:ℝ)) * row9 + ((-115:ℝ)/12) * row10 + ((3713:ℝ)/720) * row11

#print axioms third_block_19
end
end EHReflect.Moments
