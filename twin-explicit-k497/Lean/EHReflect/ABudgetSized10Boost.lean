import EHReflect.ABudgetSized10Guard
import EHReflect.SizedBoost

/-! Quadrature for all marked and unmarked squares, with separate bounds for the coefficients and the main term. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X p : ℕ} {B D₁ K a s w : ℝ} {F : ℝ → ℝ}

theorem scaled10 (hw : Window X (pre X)) (hs : Sized X s)
    (he : Ends F) (hh : SmoothCost 6 K F) (hc : SmoothCost 1 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) :
    Test.norm X (Lane.squared (rescale s F)) ≤ cap10 D₁ / s := by
  rw [Test.norm,show rescale s F = fun t => F (t/s) from rfl,Lane.squared_scaled]
  exact (paired_bound10 hw hs.pos hs.le hs.large hs.pre_le he hh hc hv).2

theorem estimate10 (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (hh : SmoothCost 7 K F) (hc : SmoothCost 2 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) (hp : p ∈ points X a) :
    Test.norm X ((boost X a s F).slot p) ≤ cap10 D₁ / s := by
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl]
    exact scaled10 hw hs h.ends hh.shorten hc.shorten hv
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hq := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn]
  exact scaled10 hw hs (h.step_end hq) (hh.quotient hq) (hc.quotient hq) hv

theorem ready10 (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (ha : 0 < a) (hh : SmoothCost 7 K F) (hc : SmoothCost 2 D₁ F)
    (hv : 132*K ≤ Real.log (pre X)) :
    (boost X a s F).Ready X (B^2) (a+2*w) (3*(cap10 D₁/s)) := by
  have hu := boost_ready h hw hs ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
    (div_nonneg (by unfold cap10; positivity : 0 ≤ cap10 D₁) hs.pos.le))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (estimate10 h hw hs hh hc hv hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))

#print axioms scaled10
#print axioms estimate10
#print axioms ready10

end EHReflect.Resolution.SizedLimit
