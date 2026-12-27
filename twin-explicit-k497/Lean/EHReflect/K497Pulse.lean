import EHReflect.K497RateAlgebra
import EHReflect.PairedEventual497
noncomputable section
namespace EHReflect.Resolution.K497Integration.Rate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff
open Moments SizedLimit

variable {X p : ℕ} {B K a s w : ℝ} {F : ℝ → ℝ}

-- Actual fixed-width paired quadrature; only the derivative-energy bound is an input.
theorem slot_event (hs : 0<s) (hs' : s≤1) (hK : 0≤K)
    (h : ShortProfile B s w F) (hh : SmoothCost 7 K F)
    (hF : energy497 F≤8329)
    (hstep : ∀ t:ℝ, 0<t → energy497 (quotientStep F t)≤8329) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ℝ, ∀ p∈points X a,
      Test.norm X ((boost X a s F).slot p)≤8330/s := by
  filter_upwards [paired_eventual497 hs hs' hK (show (0:ℝ)<1 by norm_num), window_eventual] with X hX hw a p hp
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl,Test.norm,show rescale s F = fun t => F (t/s) from rfl,Lane.squared_scaled]
    apply (le_div_iff₀ hs).2
    linarith only [hX F h.ends hh.shorten,hF]
  have hp' := (upto_mem.mp ht).1
  have hn := (prime_large _ _ _ hp').ne_one
  have hq := div_pos (coord_range hw.log_pos hp').1 h.pos
  rw [if_neg hn,Test.norm,show rescale s (quotientStep F (coord X p/s)) = fun t => quotientStep F (coord X p/s) (t/s) from rfl,Lane.squared_scaled]
  apply (le_div_iff₀ hs).2
  linarith only [hX _ (h.step_end hq) (hh.quotient hq),hstep _ hq]

-- Retains the original support and coefficient controls, with sharper norm/mass inputs.
theorem ready_of_sharp (h : ShortProfile B s w F) (hw : Window X (pre X)) (hs : Sized X s)
    (ha : 0<a)
    (hslots : ∀ p∈points X a, Test.norm X ((boost X a s F).slot p)≤8330/s)
    (hmass : ∑ p∈points X a, (1/(p:ℝ))*pulse X a p≤151/100) :
    (boost X a s F).Ready X (B^2) (a+2*w) (pulseRate/s) := by
  have hu := boost_ready h hw hs ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  unfold pulseRate
  rw [mul_div_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hmass (div_nonneg (by norm_num) hs.pos.le))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (hslots p hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))

#print axioms slot_event
#print axioms ready_of_sharp
end EHReflect.Resolution.K497Integration.Rate
