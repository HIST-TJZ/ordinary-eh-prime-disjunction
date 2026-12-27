import EHReflect.K497ShiftPoint

/-! Uniformly short translates of the derivative, on a neighborhood of zero independent of row size. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff



def span : ℝ := 1/2-(1:ℝ)/8/2+edge/8

theorem translatedWide : ∃ (g : ℝ → ℝ) (B : ℝ),
    (∀ x, HasDerivAt (narrow) (g x) x) ∧ Continuous g ∧
    ∀ t : ℝ, |t| ≤ edge/8 → ShortProfile B 1 (span) (fun x => g (x+t)) := by
  let f := fun x => narrow (x-1)
  have hf : ContDiff ℝ ∞ f := narrowSmooth.comp (contDiff_id.sub contDiff_const)
  have hr : ∀ x, 2 < x → f x = 0 := fun x hx =>
    profile_zero ((by norm_num : (0:ℝ)<1/8)) (by linarith only [hx,(by norm_num : (0:ℝ)<1/8)])
  obtain ⟨B,hB⟩ := smooth_cost hf hr 6
  obtain ⟨G,hG,hc⟩ := hB.2
  let g := fun x => G (x+1)
  have hg (x : ℝ) : HasDerivAt (narrow) (g x) x := by
    have h := (hG (x+1)).comp_add_const x 1
    simpa only [f,add_sub_cancel_right] using h
  refine ⟨g,B,hg,hc.cont.comp (continuous_id.add continuous_const),?_⟩
  intro t ht
  have hz (x : ℝ) (hx : span < x) : g (x+t) = 0 := by
    rw [← (hg _).deriv]
    apply zero_deriv_tail (b:=1/2-(1/8:ℝ)/2) (fun _ hh => profile_zero ((by norm_num : (0:ℝ)<1/8)) hh.le)
    unfold span at hx
    linarith only [hx,(abs_le.mp ht).1]
  have hm : span < 1 := by norm_num [span,edge]
  refine ⟨one_pos,fun x hx => hz x (hm.trans_le hx),?_,?_⟩
  · have hu : 0 ≤ t+1 := by have hh := (abs_le.mp ht).1;norm_num [edge] at hh;linarith
    simpa only [g,add_assoc] using Mirror.costTranslate hc hu
  · intro x hx
    rw [rescale,div_one]
    exact hz x hx

#print axioms translatedWide

end EHReflect.Resolution.K497

namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short
theorem broadProfile : ∃ B,ShortProfile B 1 (1/4) broad := by
  obtain ⟨B,hB⟩ := Four.smooth_cost broadSmooth (show ∀ x,1<x→broad x=0 from fun x hx=>broadZero (by linarith)) 5
  exact ⟨B,one_pos,fun x hx=>broadZero (by linarith),hB,fun x hx=>by rw [rescale,div_one];exact broadZero hx.le⟩
#print axioms broadProfile
end EHReflect.Resolution.K497
