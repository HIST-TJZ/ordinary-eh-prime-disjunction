import EHReflect.FractionWindow
import EHReflect.Cutoff

/-! Two simultaneous bounds on a dyadic band with the tilted rank weights. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {u v ε M : ℝ} {g F : ℝ → ℝ}
def price (m : ℕ) (u v : ℝ) (F : ℝ → ℝ) := bandTotal m u v 1 weight (rankSq F)

theorem priceAll (hu : 0 < u) (he : 0 < ε) (hM : 0 ≤ M) (hF : ProfileTest F)
    (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ M) (hz : Inside g (3*radius ε)) (m : ℕ) :
    price m u v F ≤ 1440*ε^6*M^2 := by
  have h₁ := square hu zero_lt_one le_rfl hF hd hg hM (fun x _ => hb x) m
  refine (bandTotal_le hu le_rfl weightNN (rankSq_test hF) (fun _ => sq_nonneg _) m).trans
    (h₁.trans (window he hM zero_lt_one (sub_le_self _ (radiusNN ε)) le_rfl hg hb ?_))
  intro x hx
  exact hz x (by linarith only [hx,radiusNN ε])

theorem weightDec (i : ℕ) : weight (i+1) ≤ weight i := by
  unfold weight
  rw [pow_succ _ (i+1)]
  exact mul_le_of_le_one_right (weightNN i) tilt_le

theorem paidStep (hu : 0 < u) (he : 0 < ε) (hM : 0 ≤ M) (hF : ProfileTest F)
    (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hb : ∀ x h, 0 < h → |stepDiff g h x| ≤ M*h)
    (hz : Inside g (3*radius ε)) {x : ℝ} (hx : 0 < x) (hx' : x < 1) (hx'' : x ≤ radius ε)
    (m : ℕ) :
    rankTotal m u (1-x) (fun i => weight (i+1)) (fun l => rankSq F (x::l)) ≤
      1440*ε^6*(M*x)^2 := by
  have hstep : (fun l => rankSq F (x::l)) = rankSq (stepDiff F x) := by
    funext l
    rw [rankSq,Q_step,rankSq]
  rw [hstep]
  have hs := sub_pos.mpr hx'
  have hs' := sub_le_self (1:ℝ) hx.le
  have hg' := stepDiff_continuous hg x
  have hb' (t : ℝ) := hb t x hx
  have h₁ := square hu hs hs' (hF.step hx.le) (stepDiff_deriv hd x) hg' (mul_nonneg hM hx.le)
    (fun t _ => hb' t) m
  have h₂ := window he (mul_nonneg hM hx.le) hs (sub_le_sub_left hx'' 1) hs'
    hg' hb' (hz.step hx.le hx'')
  exact (rankTotal_mono hu hs' (rankSq_test (hF.step hx.le)) (rankSq_test (hF.step hx.le))
    (fun _ _ _ => mul_le_mul_of_nonneg_right (weightDec _) (sq_nonneg _)) m).trans (h₁.trans h₂)

theorem priceSmall (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) (hv' : v ≤ radius ε)
    (he : 0 < ε) (hM : 0 ≤ M) (hF : ProfileTest F)
    (hd : ∀ x, HasDerivAt F (g x) x) (hg : Continuous g)
    (hb : ∀ x h, 0 < h → |stepDiff g h x| ≤ M*h)
    (hz : Inside g (3*radius ε)) (m : ℕ) :
    price m u v F ≤ 1440*ε^6*M^2*v^2 := by
  have hv₀ := hu.trans_le huv
  cases m with
  | zero =>
    simp only [price,bandTotal,rankTotal,range_zero,sum_empty]
    positivity
  | succ m =>
    rw [show 1440*ε^6*M^2*v^2=v*(1440*ε^6*M^2*v) by ring]
    apply band_bound hu huv hv le_rfl (rankSq_test hF) (fun _ => sq_nonneg _) (Q_pow_symm _ _)
      weightNN m (by positivity)
    intro x hx
    have hp := hu.trans hx.1
    refine (paidStep hu he hM hF hd hg hb hz hp (hx.2.trans_lt hv) (hx.2.trans hv') m).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hx.2 (show 0 ≤ 1440*ε^6*M^2*x by positivity)]

#print axioms priceAll
#print axioms weightDec
#print axioms paidStep
#print axioms priceSmall
end EHReflect.Fractional
