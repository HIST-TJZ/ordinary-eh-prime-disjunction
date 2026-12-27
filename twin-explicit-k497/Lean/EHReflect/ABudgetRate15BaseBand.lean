import EHReflect.ABudgetSized4HalfBoost
import EHReflect.ShortBands

/-! Use the eventual uniform shield and the second derivative price for every dyadic band. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15Base
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit 

variable {o : Mode} {X k N i : ℕ} {δ b r D B C L K : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem pulse (h : AbsRoom o X k δ b r D f) (hC : Guard X C)
    (hf : ShortProfile B r r F) (hh' : SmoothCost 7 K F) (hl : SmoothCost 2 L F)
    (hrough : 1+Real.log (pre X)≤r*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X)) (i : ℕ) :
    o.charge X k (fun x T Z => f x * (energyAt X r r F i T * shieldAt X b Z)) ≤
      o.ratio X * (3*(SizedLimit.cap4half L/r) * (C/b * probe X k f)) +
      D*B^2 * Test.totalError δ k X := by
  have hh := h.bands
  have hr : Sized X r :=
    (floor_size hh.window).up hh.cut hh.small.le
  have ht := SizedLimit.ready4half hf hh.window hlog hr hrough (bandTop_pos hh.pos i) hh' hl hv
  refine incomeBound ht h.stage hC h.size h.prefix_ok ?_ true
  intro x hx hx' he
  linarith only [h.fits x hx hx' he,bandTop_le hh.pos i]

theorem rough_band (h : AbsRoom o X k δ b r D f) (hC : Guard X C) (i : ℕ) :
    (dy i)^2 * o.charge X k (fun x T Z => f x * (roughAt X r i T * shieldAt X b Z)) ≤
      o.ratio X * (4*C/r * (C/b * probe X k f)) + D * Test.totalError δ k X := by
  have hs := h.bands.size i
  have ht := ShortShift.plain hC hs
  have hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+2*bandFloor X r i+2*b ≤ 1-o.loss-δ := by
    intro x hx hx' he
    linarith only [h.fits x hx hx' he,h.bands.le i,h.bands.pos]
  have hh := incomeBound ht h.stage hC h.size h.prefix_ok hw true
  simp only [Batch.weighted_first,Batch.simple_read,mul_one] at hh
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (dy i))).trans ?_
  rw [mul_add,mul_left_comm ((dy i)^2) (o.ratio X),← mul_assoc ((dy i)^2) (C / _)]
  have hn := h.prefix_ok.pos
  have he := Test.totalError_nn δ k X
  have hp := probe_nn h.prefix_ok.nonneg X k
  have hb := h.size.pos
  have hc := hC.pos
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (bandFloor_ratio h.bands hc.le i) (by positivity))
      (h.stage.allowed.ratio_nn _))
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (dy_pos i).le (dy_le i)))


#print axioms pulse
#print axioms rough_band

end EHReflect.Resolution.ABudgetRate15Base
