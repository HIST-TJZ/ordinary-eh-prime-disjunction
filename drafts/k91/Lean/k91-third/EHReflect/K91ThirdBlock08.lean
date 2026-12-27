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

theorem third_block_08 : ((4:ℝ)) * integralMom (error f) [0,0] + ((-7:ℝ)/72) * integralMom (error f) [0,0,0,0,0,0,0] + ((1:ℝ)/18) * integralMom (error f) [0,0,0,0,0,0,1] + ((145:ℝ)/12) * integralMom (error f) [0,0,2] + ((-213:ℝ)/20) * integralMom (error f) [0,0,3] + ((4:ℝ)/3) * integralMom (error f) [0,0,5] + ((145:ℝ)/24) * integralMom (error f) [0,1,1] + ((-213:ℝ)/20) * integralMom (error f) [0,1,2] + ((4:ℝ)/3) * integralMom (error f) [0,1,4] + ((4:ℝ)/3) * integralMom (error f) [0,2,3] + ((-145:ℝ)/8) * integralMom (error f) [0,3] + ((133:ℝ)/10) * integralMom (error f) [0,4] + ((2:ℝ)) * integralMom (error f) [0,5] + ((-1:ℝ)) * integralMom (error f) [1] + ((-3:ℝ)) * integralMom (error f) [1,0] + ((-43:ℝ)/6) * integralMom (error f) [1,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((7:ℝ)/72) * integralMom (error f) [1,0,0,0,0,0] + ((-1:ℝ)/18) * integralMom (error f) [1,0,0,0,0,1] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((43:ℝ)/10) * integralMom (error f) [1,0,0,1] + ((1:ℝ)) * integralMom (error f) [1,1] + ((4:ℝ)/3) * integralMom (error f) [1,4] + ((2:ℝ)/3) * integralMom (error f) [1,5] + ((-3:ℝ)) * integralMom (error f) [2] + ((2:ℝ)) * integralMom (error f) [2,0] + ((43:ℝ)/15) * integralMom (error f) [2,0,0,0] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] + ((-4:ℝ)) * integralMom (error (error f)) [0] + ((7:ℝ)/12) * integralMom (error (error f)) [0,0,0,0,0,0] + ((-7:ℝ)/18) * integralMom (error (error f)) [0,0,0,0,0,1] + ((-145:ℝ)/6) * integralMom (side (error f)) [0,2] + ((213:ℝ)/8) * integralMom (side (error f)) [0,3] + ((-14:ℝ)/3) * integralMom (side (error f)) [0,5] ≤ ((0:ℝ))*δ := by
  have row0 : ((2:ℝ)/3) * integralMom (error f) [0,0,2] + ((1:ℝ)/3) * integralMom (error f) [0,1,1] + ((-1:ℝ)) * integralMom (error f) [0,3] + ((-4:ℝ)/3) * integralMom (side (error f)) [0,2] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,0] = integralMom (error f) [0,0,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0] at hv
    linarith only [hv]
  have row1 : ((-1:ℝ)) * integralMom (error f) [0,4] + ((5:ℝ)/6) * integralMom (error f) [0,5] + ((1:ℝ)/6) * integralMom (error f) [1,4] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,4]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row2 : ((1:ℝ)/2) * integralMom (error f) [0,0,3] + ((1:ℝ)/2) * integralMom (error f) [0,1,2] + ((-1:ℝ)) * integralMom (error f) [0,4] + ((-5:ℝ)/4) * integralMom (side (error f)) [0,3] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,2,1] = integralMom (error f) [0,1,2] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,3,0] = integralMom (error f) [0,0,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row3 : ((-1:ℝ)) * integralMom (error f) [0,5] + ((6:ℝ)/7) * integralMom (error f) [0,6] + ((1:ℝ)/7) * integralMom (error f) [1,5] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[0,5]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row4 : ((1:ℝ)/3) * integralMom (error f) [0,0,5] + ((1:ℝ)/3) * integralMom (error f) [0,1,4] + ((1:ℝ)/3) * integralMom (error f) [0,2,3] + ((-1:ℝ)) * integralMom (error f) [0,6] + ((-7:ℝ)/6) * integralMom (side (error f)) [0,5] = 0 := by
    have hv := source_marked_tail91 hf.error_all (error_tail hs) 0 [] [] 5
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [0,3,2] = integralMom (error f) [0,2,3] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p1 : integralMom (error f) [0,4,1] = integralMom (error f) [0,1,4] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    have p2 : integralMom (error f) [0,5,0] = integralMom (error f) [0,0,5] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 0 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row5 : ((-1:ℝ)) * integralMom (error f) [1] + ((1:ℝ)) * integralMom (error f) [2] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row6 : ((1:ℝ)) * integralMom (error f) [0,0] + ((-1:ℝ)) * integralMom (error f) [1] + ((-1:ℝ)) * integralMom (error (error f)) [0] = 0 := by
    have hv := source_marked_head91 hf.error_all [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row7 : ((-1:ℝ)) * integralMom (error f) [1,0] + ((1:ℝ)/3) * integralMom (error f) [1,1] + ((2:ℝ)/3) * integralMom (error f) [2,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row8 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0] + ((3:ℝ)/5) * integralMom (error f) [1,0,0,1] + ((2:ℝ)/5) * integralMom (error f) [2,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,1,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,1,0,0] = integralMom (error f) [1,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1] at hv
    linarith only [hv]
  have row9 : ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0] + ((2:ℝ)/3) * integralMom (error f) [1,0,0,0,1] + ((1:ℝ)/3) * integralMom (error f) [2,0,0,0,0] = 0 := by
    have hv := generalized_moment_mass hf.error_all (w:=[1,0,0,0,0]) (by decide)
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (error f) [1,0,0,1,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p1 : integralMom (error f) [1,0,1,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    have p2 : integralMom (error f) [1,1,0,0,0] = integralMom (error f) [1,0,0,0,1] := by
      exact integralMom_tail_perm hf.error_all (error_tail hs) 1 (by decide)
    simp only [p0,p1,p2] at hv
    linarith only [hv]
  have row10 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,0] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,0] + ((-6:ℝ)) * integralMom (error (error f)) [0,0,0,0,0,0] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0,0] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  have row11 : ((1:ℝ)) * integralMom (error f) [0,0,0,0,0,0,1] + ((-1:ℝ)) * integralMom (error f) [1,0,0,0,0,1] + ((-7:ℝ)) * integralMom (error (error f)) [0,0,0,0,0,1] = 0 := by
    have hv := source_marked_head91 hf.error_all [0,0,0,0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    linarith only [hv]
  linear_combination ((145:ℝ)/8) * row0 + ((8:ℝ)) * row1 + ((-213:ℝ)/10) * row2 + ((14:ℝ)/3) * row3 + ((4:ℝ)) * row4 + ((-3:ℝ)) * row5 + ((4:ℝ)) * row6 + ((3:ℝ)) * row7 + ((43:ℝ)/6) * row8 + ((1:ℝ)) * row9 + ((-7:ℝ)/72) * row10 + ((1:ℝ)/18) * row11

#print axioms third_block_08
end
end EHReflect.Moments
