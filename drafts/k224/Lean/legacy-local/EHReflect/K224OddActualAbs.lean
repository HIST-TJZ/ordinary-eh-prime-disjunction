import EHReflect.K224OddDual
import EHReflect.K224MomentCanonical
namespace EHReflect.Moments
noncomputable section
open Filter MeasureTheory Finset
set_option maxHeartbeats 0
set_option maxRecDepth 4000
def oddVectorAbs (f : Parts→ℝ) (i : Fin 55) : ℝ :=
  match i.val with
  | 0=>centerF f [0]
  | 1=>centerF f [0,0]
  | 2=>centerF f [0,0,0]
  | 3=>centerF f [0,0,0,0]
  | 4=>centerF f [0,0,0,0,0]
  | 5=>centerF f [0,0,0,0,0,0]
  | 6=>centerF f [0,0,0,0,1]
  | 7=>centerF f [0,0,0,1]
  | 8=>centerF f [0,0,0,2]
  | 9=>centerF f [0,0,1]
  | 10=>centerF f [0,0,1,1]
  | 11=>centerF f [0,0,2]
  | 12=>centerF f [0,0,3]
  | 13=>centerF f [0,1]
  | 14=>centerF f [0,1,1]
  | 15=>centerF f [0,1,2]
  | 16=>centerF f [0,2]
  | 17=>centerF f [0,3]
  | 18=>centerF f [0,4]
  | 19=>centerF f [1]
  | 20=>centerF f [1,1]
  | 21=>centerF f [1,1,1]
  | 22=>centerF f [1,2]
  | 23=>centerF f [1,3]
  | 24=>centerF f [2]
  | 25=>centerF f [2,2]
  | 26=>centerF f [3]
  | 27=>centerF f [4]
  | 28=>centerF f [5]
  | 29=>centerE f [0]
  | 30=>centerE f [0,0]
  | 31=>centerE f [0,0,0]
  | 32=>centerE f [0,0,0,0]
  | 33=>centerE f [0,0,0,0,0]
  | 34=>centerE f [0,0,0,1]
  | 35=>centerE f [0,0,1]
  | 36=>centerE f [0,0,2]
  | 37=>centerE f [0,1]
  | 38=>centerE f [0,1,1]
  | 39=>centerE f [0,2]
  | 40=>centerE f [0,3]
  | 41=>centerE f [1]
  | 42=>centerE f [1,0]
  | 43=>centerE f [1,0,0]
  | 44=>centerE f [1,0,0,0]
  | 45=>centerE f [1,0,1]
  | 46=>centerE f [1,1]
  | 47=>centerE f [1,2]
  | 48=>centerE f [2]
  | 49=>centerE f [2,0]
  | 50=>centerE f [2,0,0]
  | 51=>centerE f [2,1]
  | 52=>centerE f [3]
  | 53=>centerE f [3,0]
  | 54=>centerE f [4]
  | _=>0
theorem odd_dual_actual_abs {f : Parts→ℝ} (hf : AllTests f) (hs : SymmetricTest f) {head mixed : ℝ}
    (hh : 0 ≤ head) (hm : 0 ≤ mixed)
    (H : ∀ k i, i ≤ k → ∀ᵐ t ∂simplex k 1, |defect i (error f) t| ≤ if i=0 then head else mixed) :
    |centerF f [1,1,1]| ≤ 20*head+15*mixed := by
  have eq0 : ((1:ℝ)) * centerF f [0] = 0 := by
    have hv := centerF_anchor f
    linarith only [hv]
  have eq1 : ((-1:ℝ)) * centerF f [0] + ((1:ℝ)) * centerF f [1] = 0 := by
    have hv := centeredF_mass hf [0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq3 : ((-1:ℝ)) * centerF f [0,0,0] + ((1:ℝ)) * centerF f [0,0,1] = 0 := by
    have hv := centeredF_mass hf [0,0,0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerF f [0,1,0]=centerF f [0,0,1] := centerF_perm hf hs (by decide)
    have p1 : centerF f [1,0,0]=centerF f [0,0,1] := centerF_perm hf hs (by decide)
    rw [p0,p1] at hv
    linarith only [hv]
  have eq4 : ((-1:ℝ)) * centerF f [0,0,0,0] + ((1:ℝ)) * centerF f [0,0,0,1] = 0 := by
    have hv := centeredF_mass hf [0,0,0,0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerF f [0,0,1,0]=centerF f [0,0,0,1] := centerF_perm hf hs (by decide)
    have p1 : centerF f [0,1,0,0]=centerF f [0,0,0,1] := centerF_perm hf hs (by decide)
    have p2 : centerF f [1,0,0,0]=centerF f [0,0,0,1] := centerF_perm hf hs (by decide)
    rw [p0,p1,p2] at hv
    linarith only [hv]
  have eq7 : ((-1:ℝ)) * centerF f [0,0,0,1] + ((2:ℝ)/5) * centerF f [0,0,0,2] + ((3:ℝ)/5) * centerF f [0,0,1,1] = 0 := by
    have hv := centeredF_mass hf [0,0,0,1] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerF f [0,1,0,1]=centerF f [0,0,1,1] := centerF_perm hf hs (by decide)
    have p1 : centerF f [1,0,0,1]=centerF f [0,0,1,1] := centerF_perm hf hs (by decide)
    rw [p0,p1] at hv
    linarith only [hv]
  have eq9 : ((1:ℝ)) * centerF f [0,0,0,0,1] + ((-1:ℝ)) * centerF f [0,0,0,2] + ((-5:ℝ)/2) * centerE f [1,0,0,0] = 0 := by
    have hv := centerF_source hf hs [0,0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [0,0,0,1,0]=centerF f [0,0,0,0,1] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq11 : ((1:ℝ)) * centerF f [0,0,0,0] + ((-1:ℝ)) * centerF f [0,0,1] + ((-3:ℝ)) * centerE f [0,0,0] = 0 := by
    have hv := centerF_source hf hs [0,0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    linarith only [hv]
  have eq13 : ((1:ℝ)) * centerF f [0,0,0,0,1] + ((-1:ℝ)) * centerF f [0,0,1,1] + ((-5:ℝ)) * centerE f [0,0,0,1] = 0 := by
    have hv := centerF_source hf hs [0,0,1] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [0,0,1,0,0]=centerF f [0,0,0,0,1] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq14 : ((-1:ℝ)) * centerF f [0,0,2] + ((3:ℝ)/5) * centerF f [0,0,3] + ((2:ℝ)/5) * centerF f [0,1,2] = 0 := by
    have hv := centeredF_mass hf [0,0,2] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerF f [1,0,2]=centerF f [0,1,2] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq15 : ((1:ℝ)) * centerF f [0,0,0,1] + ((-1:ℝ)) * centerF f [0,0,2] + ((-2:ℝ)) * centerE f [1,0,0] = 0 := by
    have hv := centerF_source hf hs [0,0] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [0,0,1,0]=centerF f [0,0,0,1] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq16 : ((2:ℝ)/3) * centerF f [0,0,0,2] + ((1:ℝ)/3) * centerF f [0,0,1,1] + ((-1:ℝ)) * centerF f [0,0,3] + ((-5:ℝ)/3) * centerE f [2,0,0] = 0 := by
    have hv := centerF_source hf hs [0,0] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [0,0,2,0]=centerF f [0,0,0,2] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq18 : ((1:ℝ)) * centerF f [0,0,0] + ((-1:ℝ)) * centerF f [0,1] + ((-2:ℝ)) * centerE f [0,0] = 0 := by
    have hv := centerF_source hf hs [0] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    linarith only [hv]
  have eq20 : ((1:ℝ)) * centerF f [0,0,0,1] + ((-1:ℝ)) * centerF f [0,1,1] + ((-4:ℝ)) * centerE f [0,0,1] = 0 := by
    have hv := centerF_source hf hs [0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    linarith only [hv]
  have eq22 : ((1:ℝ)) * centerF f [0,0,0,2] + ((-1:ℝ)) * centerF f [0,1,2] + ((-5:ℝ)) * centerE f [0,0,2] = 0 := by
    have hv := centerF_source hf hs [0] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    linarith only [hv]
  have eq27 : ((2:ℝ)/3) * centerF f [0,0,2] + ((1:ℝ)/3) * centerF f [0,1,1] + ((-1:ℝ)) * centerF f [0,3] + ((-4:ℝ)/3) * centerE f [2,0] = 0 := by
    have hv := centerF_source hf hs [0] [] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [0,2,0]=centerF f [0,0,2] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq29 : ((-1:ℝ)) * centerF f [1] + ((1:ℝ)) * centerF f [2] = 0 := by
    have hv := centeredF_mass hf [1] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq35 : ((1:ℝ)) * centerF f [0,0,1,1] + ((-1:ℝ)) * centerF f [1,1,1] + ((-5:ℝ)) * centerE f [0,1,1] = 0 := by
    have hv := centerF_source hf hs [1] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [1,0,0,1]=centerF f [0,0,1,1] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq39 : ((1:ℝ)) * centerF f [0,1,1] + ((-1:ℝ)) * centerF f [1,2] + ((-2:ℝ)) * centerE f [1,1] = 0 := by
    have hv := centerF_source hf hs [1] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [1,0,1]=centerF f [0,1,1] := centerF_perm hf hs (by decide)
    have p1 : centerF f [1,1,0]=centerF f [0,1,1] := centerF_perm hf hs (by decide)
    rw [p0,p1] at hv
    linarith only [hv]
  have eq42 : ((-1:ℝ)) * centerF f [2] + ((1:ℝ)) * centerF f [3] = 0 := by
    have hv := centeredF_mass hf [2] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq43 : ((1:ℝ)) * centerF f [0,1] + ((-1:ℝ)) * centerF f [2] + ((-1:ℝ)) * centerE f [1] = 0 := by
    have hv := centerF_source hf hs [] [] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [1,0]=centerF f [0,1] := centerF_perm hf hs (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq46 : ((-1:ℝ)) * centerF f [3] + ((1:ℝ)) * centerF f [4] = 0 := by
    have hv := centeredF_mass hf [3] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq49 : ((1:ℝ)/2) * centerF f [0,3] + ((1:ℝ)/2) * centerF f [1,2] + ((-1:ℝ)) * centerF f [4] + ((-1:ℝ)) * centerE f [3] = 0 := by
    have hv := centerF_source hf hs [] [] 3
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerF f [2,1]=centerF f [1,2] := centerF_perm hf hs (by decide)
    have p1 : centerF f [3,0]=centerF f [0,3] := centerF_perm hf hs (by decide)
    rw [p0,p1] at hv
    linarith only [hv]
  have eq54 : ((-1:ℝ)) * centerE f [0,0,0] + ((2:ℝ)/3) * centerE f [0,0,1] + ((1:ℝ)/3) * centerE f [1,0,0] = 0 := by
    have hv := centeredE_mass hf [0,0,0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerE f [0,1,0]=centerE f [0,0,1] := centerE_perm hf hs 0 (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq56 : ((-1:ℝ)) * centerE f [0,0,1] + ((1:ℝ)/2) * centerE f [0,0,2] + ((1:ℝ)/4) * centerE f [0,1,1] + ((1:ℝ)/4) * centerE f [1,0,1] = 0 := by
    have hv := centeredE_mass hf [0,0,1] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq59 : ((-1:ℝ)) * centerE f [1] + ((1:ℝ)) * centerE f [2] = 0 := by
    have hv := centeredE_mass hf [1] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq61 : ((-1:ℝ)) * centerE f [1,0,0] + ((1:ℝ)/2) * centerE f [1,0,1] + ((1:ℝ)/2) * centerE f [2,0,0] = 0 := by
    have hv := centeredE_mass hf [1,0,0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    have p0 : centerE f [1,1,0]=centerE f [1,0,1] := centerE_perm hf hs 1 (by decide)
    rw [p0] at hv
    linarith only [hv]
  have eq62 : ((-1:ℝ)) * centerE f [1,1] + ((1:ℝ)/2) * centerE f [1,2] + ((1:ℝ)/2) * centerE f [2,1] = 0 := by
    have hv := centeredE_mass hf [1,1] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq63 : ((-1:ℝ)) * centerE f [2] + ((1:ℝ)) * centerE f [3] = 0 := by
    have hv := centeredE_mass hf [2] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have eq64 : ((-1:ℝ)) * centerE f [2,0] + ((1:ℝ)/4) * centerE f [2,1] + ((3:ℝ)/4) * centerE f [3,0] = 0 := by
    have hv := centeredE_mass hf [2,0] (by decide)
    norm_num [Finset.sum_range_succ,wordBump,grade,List.getD_cons_zero,List.getD_cons_succ] at hv
    linarith only [hv]
  have le8 : ((1:ℝ)) * centerE f [0,0,0,1] + ((-1:ℝ)) * centerE f [0,1,1] ≤ ((4:ℝ))*mixed := by
    have hv := centeredE_gap hf hh hm H [0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have ge8 : -(((1:ℝ)) * centerE f [0,0,0,1] + ((-1:ℝ)) * centerE f [0,1,1]) ≤ ((4:ℝ))*mixed := by
    have hv := centeredE_gap hf hh hm H [0] [1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have le17 : ((-1:ℝ)) * centerE f [0,0] + ((1:ℝ)) * centerE f [1] ≤ ((1:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge17 : -(((-1:ℝ)) * centerE f [0,0] + ((1:ℝ)) * centerE f [1]) ≤ ((1:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have le25 : ((-1:ℝ)) * centerE f [0,0,0,1] + ((1:ℝ)) * centerE f [1,0,1] ≤ ((4:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge25 : -(((-1:ℝ)) * centerE f [0,0,0,1] + ((1:ℝ)) * centerE f [1,0,1]) ≤ ((4:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [0,1] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have le33 : ((-1:ℝ)) * centerE f [0,0,2] + ((1:ℝ)) * centerE f [1,2] ≤ ((4:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge33 : -(((-1:ℝ)) * centerE f [0,0,2] + ((1:ℝ)) * centerE f [1,2]) ≤ ((4:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [2] 0
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have le41 : ((-1:ℝ)/2) * centerE f [0,0,0,1] + ((-1:ℝ)/2) * centerE f [1,0,0,0] + ((1:ℝ)) * centerE f [2,0,0] ≤ ((2:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerE f [0,1,0,0]=centerE f [0,0,0,1] := centerE_perm hf hs 0 (by decide)
    rw [p0] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge41 : -(((-1:ℝ)/2) * centerE f [0,0,0,1] + ((-1:ℝ)/2) * centerE f [1,0,0,0] + ((1:ℝ)) * centerE f [2,0,0]) ≤ ((2:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [0,0] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerE f [0,1,0,0]=centerE f [0,0,0,1] := centerE_perm hf hs 0 (by decide)
    rw [p0] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have le43 : ((-1:ℝ)/2) * centerE f [0,1,1] + ((-1:ℝ)/2) * centerE f [1,0,1] + ((1:ℝ)) * centerE f [2,1] ≤ ((2:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge43 : -(((-1:ℝ)/2) * centerE f [0,1,1] + ((-1:ℝ)/2) * centerE f [1,0,1] + ((1:ℝ)) * centerE f [2,1]) ≤ ((2:ℝ))*head := by
    have hv := centeredE_gap hf hh hm H [] [1] 1
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have le49 : ((-1:ℝ)/3) * centerE f [0,0,2] + ((-1:ℝ)/3) * centerE f [1,0,1] + ((-1:ℝ)/3) * centerE f [2,0,0] + ((1:ℝ)) * centerE f [3,0] ≤ ((4:ℝ)/3)*head := by
    have hv := centeredE_gap hf hh hm H [] [0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerE f [0,2,0]=centerE f [0,0,2] := centerE_perm hf hs 0 (by decide)
    have p1 : centerE f [1,1,0]=centerE f [1,0,1] := centerE_perm hf hs 1 (by decide)
    rw [p0,p1] at hv
    have hv1 := (abs_le.mp hv).1
    linarith only [hv1]
  have ge49 : -(((-1:ℝ)/3) * centerE f [0,0,2] + ((-1:ℝ)/3) * centerE f [1,0,1] + ((-1:ℝ)/3) * centerE f [2,0,0] + ((1:ℝ)) * centerE f [3,0]) ≤ ((4:ℝ)/3)*head := by
    have hv := centeredE_gap hf hh hm H [] [0] 2
    norm_num [splitGap,av,coeff,parent,child,grade,Finset.sum_range_succ] at hv
    have p0 : centerE f [0,2,0]=centerE f [0,0,2] := centerE_perm hf hs 0 (by decide)
    have p1 : centerE f [1,1,0]=centerE f [1,0,1] := centerE_perm hf hs 1 (by decide)
    rw [p0,p1] at hv
    have hv1 := (abs_le.mp hv).2
    linarith only [hv1]
  have h := EHReflect.Resolution.K224.odd_dual (oddVectorAbs f) head mixed
  norm_num [oddVectorAbs] at h eq0 eq1 eq3 eq4 eq7 eq9 eq11 eq13 eq14 eq15 eq16 eq18 eq20 eq22 eq27 eq29 eq35 eq39 eq42 eq43 eq46 eq49 eq54 eq56 eq59 eq61 eq62 eq63 eq64 le8 le17 le25 le33 le41 le43 le49 ge8 ge17 ge25 ge33 ge41 ge43 ge49
  have hu := h eq0 eq1 eq3 eq4 eq7 eq9 eq11 eq13 eq14 eq15 eq16 eq18 eq20 eq22 eq27 eq29 eq35 eq39 eq42 eq43 eq46 eq49 eq54 eq56 eq59 eq61 eq62 eq63 eq64 le8 le17 le25 le33 le41 le43 le49
  have hn := EHReflect.Resolution.K224.odd_dual (fun i=>-oddVectorAbs f i) head mixed
  norm_num [oddVectorAbs] at hn
  have hl : -centerF f [1,1,1] ≤ 20*head+15*mixed := hn (by linarith only [eq0]) (by linarith only [eq1]) (by linarith only [eq3]) (by linarith only [eq4]) (by linarith only [eq7]) (by linarith only [eq9]) (by linarith only [eq11]) (by linarith only [eq13]) (by linarith only [eq14]) (by linarith only [eq15]) (by linarith only [eq16]) (by linarith only [eq18]) (by linarith only [eq20]) (by linarith only [eq22]) (by linarith only [eq27]) (by linarith only [eq29]) (by linarith only [eq35]) (by linarith only [eq39]) (by linarith only [eq42]) (by linarith only [eq43]) (by linarith only [eq46]) (by linarith only [eq49]) (by linarith only [eq54]) (by linarith only [eq56]) (by linarith only [eq59]) (by linarith only [eq61]) (by linarith only [eq62]) (by linarith only [eq63]) (by linarith only [eq64]) (by linarith only [ge8]) (by linarith only [ge17]) (by linarith only [ge25]) (by linarith only [ge33]) (by linarith only [ge41]) (by linarith only [ge43]) (by linarith only [ge49])
  exact abs_le.mpr ⟨by linarith only [hl],hu⟩
#print axioms odd_dual_actual_abs
end
end EHReflect.Moments
