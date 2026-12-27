import EHReflect.ABudgetSized4HalfGuard
import EHReflect.SizedBoost

/-! Quadrature for all marked and unmarked squares, with separate bounds for the coefficients and the main term. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X p : ℕ} {B D₁ K a s w : ℝ} {F : ℝ → ℝ}

theorem scaled4half (hw : Window X (pre X)) (hlog : 32≤Real.log (pre X)) (hs : Sized X s) (hrough : 1+Real.log (pre X)≤s*Real.log X)
    (he : Ends F) (hh : SmoothCost 6 K F) (hc : SmoothCost 1 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) :
    Test.norm X (Lane.squared (rescale s F)) ≤ cap4half D₁ / s := by
  rw [Test.norm,show rescale s F = fun t => F (t/s) from rfl,Lane.squared_scaled]
  exact (paired_bound4half hw hlog hs.pos hs.le hs.large hs.pre_le hrough he hh hc hv).2

theorem estimate4half (h : ShortProfile B s w F) (hw : Window X (pre X)) (hlog : 32≤Real.log (pre X)) (hs : Sized X s) (hrough : 1+Real.log (pre X)≤s*Real.log X)
    (hh : SmoothCost 7 K F) (hc : SmoothCost 2 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) (hp : p ∈ points X a) :
    Test.norm X ((boost X a s F).slot p) ≤ cap4half D₁ / s := by
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl]
    exact scaled4half hw hlog hs hrough h.ends hh.shorten hc.shorten hv
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hq := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn]
  exact scaled4half hw hlog hs hrough (h.step_end hq) (hh.quotient hq) (hc.quotient hq) hv

theorem ready4half (h : ShortProfile B s w F) (hw : Window X (pre X)) (hlog : 32≤Real.log (pre X)) (hs : Sized X s) (hrough : 1+Real.log (pre X)≤s*Real.log X)
    (ha : 0 < a) (hh : SmoothCost 7 K F) (hc : SmoothCost 2 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) :
    (boost X a s F).Ready X (B^2) (a+2*w) (3*(cap4half D₁/s)) := by
  have hu := boost_ready h hw hs ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
    (div_nonneg (by unfold cap4half; positivity : 0 ≤ cap4half D₁) hs.pos.le))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (estimate4half h hw hlog hs hrough hh hc hv hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))

#print axioms scaled4half
#print axioms estimate4half
#print axioms ready4half

end EHReflect.Resolution.SizedLimit
