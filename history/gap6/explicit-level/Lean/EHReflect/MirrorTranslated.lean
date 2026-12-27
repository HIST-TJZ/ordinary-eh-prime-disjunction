import EHReflect.MirrorBasic

/-! Uniformly short translates of the derivative, on a neighborhood of zero independent of row size. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {j k : ℕ} {t B : ℝ} {F : ℝ → ℝ}

theorem costTranslate {n : ℕ} (h : SmoothCost n B F) (ht : 0 ≤ t) :
    SmoothCost n B (fun x => F (x+t)) := by
  induction n generalizing F with
  | zero => exact ⟨h.cont.comp (continuous_id.add continuous_const),fun x hx =>
      h.bound _ (add_nonneg hx ht)⟩
  | succ n ih =>
    obtain ⟨g,hg,hu⟩ := h.2
    exact ⟨fun x hx => h.bound _ (add_nonneg hx ht),fun x => g (x+t),
      fun x => (hg (x+t)).comp_add_const _ _,ih hu⟩

def span (j k : ℕ) := 1/2-Four.width j/2+edge j k/8

theorem translated (j k : ℕ) : ∃ (g : ℝ → ℝ) (B : ℝ),
    (∀ x, HasDerivAt (approximant j) (g x) x) ∧ Continuous g ∧
    ∀ t : ℝ, |t| ≤ edge j k/8 → ShortProfile B 1 (span j k) (fun x => g (x+t)) := by
  let f := fun x => approximant j (x-1)
  have hf : ContDiff ℝ ∞ f := (Four.profile_smooth (Four.width j)).comp (contDiff_id.sub contDiff_const)
  have hr : ∀ x, 2 < x → f x = 0 := fun x hx =>
    profile_zero (Four.width_pos j) (by linarith only [hx,Four.width_pos j])
  obtain ⟨B,hB⟩ := smooth_cost hf hr 6
  obtain ⟨G,hG,hc⟩ := hB.2
  let g := fun x => G (x+1)
  have hg (x : ℝ) : HasDerivAt (approximant j) (g x) x := by
    have h := (hG (x+1)).comp_add_const x 1
    simpa only [f,add_sub_cancel_right] using h
  refine ⟨g,B,hg,hc.cont.comp (continuous_id.add continuous_const),?_⟩
  intro t ht
  have hz (x : ℝ) (hx : span j k < x) : g (x+t) = 0 := by
    rw [← (hg _).deriv]
    apply zero_deriv_tail (b:=1/2-Four.width j/2) (fun _ hh => profile_zero (Four.width_pos j) hh.le)
    unfold span at hx
    linarith only [hx,(abs_le.mp ht).1]
  have hm : span j k < 1 := by unfold span;linarith only [edge_first j k,Four.width_pos j]
  refine ⟨one_pos,fun x hx => hz x (hm.trans_le hx),?_,?_⟩
  · have hu : 0 ≤ t+1 := by linarith only [(abs_le.mp ht).1,edge_lt j k]
    simpa only [g,add_assoc] using costTranslate hc hu
  · intro x hx
    rw [rescale,div_one]
    exact hz x hx

#print axioms costTranslate
#print axioms translated

end EHReflect.Resolution.Mirror
