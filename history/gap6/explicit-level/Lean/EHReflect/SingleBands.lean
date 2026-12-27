import EHReflect.FiniteCharges

/-! The one-column absolute-sieve estimate with a fixed opposite
square and an arbitrary nonnegative prefix test. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Four

structure AbsRoom (o : Mode) (X k : ℕ) (δ b r D : ℝ) (f : Parts → ℝ) : Prop where
  stage : Stage o X δ
  bands : BandRoom X r
  size : Sized X b
  prefix_ok : PrefixBound f k D
  fits : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
    x.sum+3*r+2*b ≤ 1-o.loss-δ

def envelope (X : ℕ) (r b : ℝ) (f : Parts → ℝ) (F : ℝ → ℝ) (i : ℕ) : Payoff :=
  fun x T Z =>
    f x * (energyAt X r r F i T * shieldAt X b Z) +
    (dy i)^2 * (f x * (roughAt X r i T * shieldAt X b Z))

def absolutePay (X : ℕ) (r b : ℝ) (f : Parts → ℝ) (F : ℝ → ℝ) : Payoff :=
  fun x T Z => f x * (|weightAt X r F T| * shieldAt X b Z)

variable {o : Mode} {X k N i : ℕ} {δ b r D B C : ℝ} {f : Parts → ℝ} {F : ℝ → ℝ}

theorem AbsRoom.point (h : AbsRoom o X k δ b r D f)
    (hc : ∀ T, ResidualInt X T → ∃ i ∈ range N, InScale X r T i)
    (F : ℝ → ℝ) (x : Parts) (T Z : ℕ) (ht : ResidualInt X T) :
    absolutePay X r b f F x T Z ≤
      ∑ i ∈ range N, dy i * envelope X r b f F i x T Z := by
  obtain ⟨j,hj,hi⟩ := hc _ ht
  have hz : 0 ≤ shieldAt X b Z := shield_nn _ _ _
  have hn := h.prefix_ok.nonneg x
  have hh (i : ℕ) (_ : i ∈ range N) : 0 ≤ dy i * envelope X r b f F i x T Z := by
    have he := energy_nn X r r F i T
    have hu := rough_nn X r i T
    have hd := dy_pos i
    unfold envelope
    positivity
  apply le_trans _ (single_le_sum hh hj)
  have hs := single_am (dy_pos j).le (energy_nn X r r F j T)
    (hi.square h.bands ht le_rfl F)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hz) hn).trans_eq ?_
  simp only [envelope,roughAt,hi.rough h.bands ht]
  ring

theorem AbsRoom.boost (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C)
    (hf : ShortProfile B r r F) (i : ℕ) :
    o.charge X k (fun x T Z => f x * (energyAt X r r F i T * shieldAt X b Z)) ≤
      o.ratio X * (3*(sqConst B/r) * (C/b * probe X k f)) +
      D*B^2 * Test.totalError δ k X := by
  have hh := h.bands
  have hr : Sized X r :=
    (floor_size hh.window).up hh.cut hh.small.le
  have ht := boost_ready hf hh.window hr (bandTop_pos hh.pos i)
  refine ht.income_le h.stage hC h.size h.prefix_ok ?_ true
  intro x hx hx' he
  linarith only [h.fits x hx hx' he,bandTop_le hh.pos i]

theorem AbsRoom.simple (h : AbsRoom o X k δ b r D f) (hC : ShieldBound C) (i : ℕ) :
    (dy i)^2 * o.charge X k (fun x T Z => f x * (roughAt X r i T * shieldAt X b Z)) ≤
      o.ratio X * (4*C/r * (C/b * probe X k f)) + D * Test.totalError δ k X := by
  have hs := h.bands.size i
  have ht := Batch.simple_ready hC h.bands.window hs
  have hw : ∀ x : Parts, x.length = k → inBox x → f x ≠ 0 →
      x.sum+2*bandFloor X r i+2*b ≤ 1-o.loss-δ := by
    intro x hx hx' he
    linarith only [h.fits x hx hx' he,h.bands.le i,h.bands.pos]
  have hh := ht.income_le h.stage hC h.size h.prefix_ok hw true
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

#print axioms AbsRoom.point
#print axioms AbsRoom.simple
#print axioms AbsRoom.boost
end EHReflect.Arithmetic
