import EHReflect.OppBatch

/-! Both the marked pulse and the plain band satisfy the same opposite-column estimate. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Filter Topology MeasureTheory Four
open scoped ContDiff

variable {o : Mode} {X k N i : ℕ} {δ b r D B C : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem AbsRoom.flip_boost (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) (i : ℕ) :
    o.flipCharge X k (fun x T Z => f x * (energyAt X r r F i T * shieldAt X b Z)) ≤
      o.ratio X * (3*(sqConst B/r) * (C/b * probe X k f)) +
      D*B^2 * Test.totalError δ k X := by
  have hh := h.bands
  have hr : Sized X r :=
    (floor_size hh.window).up hh.cut hh.small.le
  have ht := boost_ready hf hh.window hr (bandTop_pos hh.pos i)
  refine ht.flipIncome_le h.stage hC h.size h.prefix_ok ?_ true
  intro x hx hx' he
  linarith only [h.fits x hx hx' he,bandTop_le hh.pos i]

theorem AbsRoom.flip_simple (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C) (i : ℕ) :
    (dy i)^2 * o.flipCharge X k (fun x T Z => f x * (roughAt X r i T * shieldAt X b Z)) ≤
      o.ratio X * (4*C/r * (C/b * probe X k f)) + D * Test.totalError δ k X := by
  have hs := h.bands.size i
  have ht := Batch.simple_ready hC h.bands.window hs
  have hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+2*bandFloor X r i+2*b ≤ 1-o.loss-δ := by
    intro x hx hx' he
    linarith only [h.fits x hx hx' he,h.bands.le i,h.bands.pos]
  have hh := ht.flipIncome_le h.stage hC h.size h.prefix_ok hw true
  simp only [Batch.flip_weighted_first,Batch.simple_read,mul_one] at hh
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


#print axioms AbsRoom.flip_boost
#print axioms AbsRoom.flip_simple
end EHReflect.Arithmetic
