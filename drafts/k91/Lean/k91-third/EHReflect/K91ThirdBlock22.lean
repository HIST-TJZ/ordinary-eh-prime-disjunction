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

theorem third_block_22 : ((13:ℝ)/9) * integralMom (side (error f)) [0,1,0,0,1] + ((3713:ℝ)/2160) * integralMom (side (error f)) [0,1,0,2] + ((1:ℝ)/9) * integralMom (side (error f)) [0,1,1,1] + ((-4:ℝ)/3) * integralMom (side (error f)) [1,1,0,1] + ((-3713:ℝ)/2160) * integralMom (side (error f)) [1,1,2] + ((-2:ℝ)/9) * integralMom (side (error f)) [1,2,1] ≤ ((7073:ℝ)/360)*δ := by
  have row0 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [1,1,0,1] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [0,1] 0 (hD 3 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,0,1] = integralMom (side (error f)) [0,1,0,0,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,0,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,0,1]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row1 : ((1:ℝ)) * integralMom (side (error f)) [0,1,0,2] + ((-1:ℝ)) * integralMom (side (error f)) [1,1,2] ≤ ((6:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [2] 0 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,0,2] = integralMom (side (error f)) [0,1,0,2] := by
      calc
        _ = integralMom (side (error f)) [1,0,0,2] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [0,2]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  have row2 : ((1:ℝ)/2) * integralMom (side (error f)) [0,1,1,1] + ((1:ℝ)/2) * integralMom (side (error f)) [1,1,0,1] + ((-1:ℝ)) * integralMom (side (error f)) [1,2,1] ≤ ((3:ℝ))*δ := by
    have hv := gap_bound_marked hf.error_all.side_all91 hδ [1] [1] 1 (hD 2 1 (by decide) (by decide) (by decide))
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ,wordBump,List.getD_cons_zero,List.getD_cons_succ,thirdE91] at hv
    have p0 : integralMom (side (error f)) [1,0,1,1] = integralMom (side (error f)) [0,1,1,1] := by
      calc
        _ = integralMom (side (error f)) [1,0,1,1] := secondDistinct_tail_perm91 hf hs 1 0 (by decide)
        _ = _ := secondDistinct_swap91 hf hs 1 0 [1,1]
    simp only [p0] at hv
    have h := (abs_le.mp hv).2
    linarith only [h]
  linear_combination ((13:ℝ)/9) * row0 + ((3713:ℝ)/2160) * row1 + ((2:ℝ)/9) * row2

#print axioms third_block_22
end
end EHReflect.Moments
