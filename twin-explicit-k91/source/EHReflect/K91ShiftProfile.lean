import EHReflect.K91SmoothedProfiles
import EHReflect.MirrorTranslated
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Short Limit Filter Topology MeasureTheory Set
open scoped ContDiff
open Resolution.Mirror

theorem shortProfile_fromCost91 {B v : ℝ} {F : ℝ→ℝ} (hB : SmoothCost 5 B F) (hv : v<1)
    (hzero : ∀ x,v<x→F x=0) : ShortProfile B 1 v F := by
  refine ⟨one_pos,fun x hx=>hzero x (hv.trans_le hx),hB,?_⟩
  intro x hx
  rw [rescale,div_one]
  exact hzero x hx

theorem shiftedSymE_profile91 :
    ∃ B : ℝ, ∀ t,|t|≤1/1000→ShortProfile B 1 (1/10) (fun x=>deriv symE91 (x+t)) := by
  let F := fun x=>symE91 (x-1)
  have hF : ContDiff ℝ ∞ F := symE_smooth91.comp (contDiff_id.sub contDiff_const)
  have hz : ∀ x,2<x→F x=0 := by
    intro x hx
    apply symE_zero91
    norm_num [symHi91,symLo91]
    linarith only [hx]
  obtain ⟨B,hB⟩ := Four.smooth_cost hF hz 6
  obtain ⟨g,hg,hc⟩ := hB.2
  have heq (x : ℝ) : g (x+1)=deriv symE91 x := by
    have H := (hg (x+1)).comp_add_const x 1
    simpa [F,add_sub_cancel_right] using H.deriv.symm
  refine ⟨B,fun t ht=>?_⟩
  have ht' : 0≤t+1 := by linarith only [(abs_le.mp ht).1]
  have hCost : SmoothCost 5 B (fun x=>deriv symE91 (x+t)) := by
    have H := costTranslate hc ht'
    convert H using 1
    funext x
    rw [←add_assoc,heq]
  refine shortProfile_fromCost91 hCost (by norm_num) ?_
  intro x hx
  apply Four.zero_deriv_tail (b:=symHi91) (fun y hy=>symE_zero91 hy.le)
  norm_num [symHi91,symLo91] at *
  linarith only [hx,(abs_le.mp ht).1]


#print axioms shiftedSymE_profile91

end EHReflect.Arithmetic.Frozen91
