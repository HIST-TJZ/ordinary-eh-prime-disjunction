import EHReflect.SpeedBase

/-! Simultaneous bounds for the polynomial moment and the front integral, in the original base. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Geo
variable {L r a d : ℕ} {ρ : ℝ}

theorem Params.box (h : Params L r a d) : Box (2^d) (Four.dy 1) := by
  have hd := h.ten
  have hg := h.large
  unfold grade at hg
  have hl : 1024 ≤ (2:ℕ)^d :=
    le_trans (by decide : 1024 ≤ (2:ℕ)^10) (pow_le_pow_right₀ (by decide) hd)
  have hi : Four.dy 1 < 1 := by norm_num [Four.dy]
  have hy := downDy 1
  have hr : 2*(1+1)*2^(1+1)+2*2^(1+1)+(1+1)+5 ≤ d := by omega
  exact ⟨hl,hi,fromPower hy hd (by omega),fromPower (dyRoom hr) hd le_rfl,
    toPower (upRank hy) hd (by omega),toPower upA hd (by omega),
    toPower upT5.squareCost hd (by omega),toPower upShield hd (by omega),
    toPower (upEven hy) hd (by omega),toPower upOdd hd (by omega)⟩

theorem Params.rough (h : Params L r a d) (hρ : Down 2 ρ (-L)) :
    2*band (bulk (2^d)) ≤ ρ/400 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 400) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := fromPower hρ h.ten (by have := h.large;unfold grade at this;omega)
  exact (w.mul h.box.upBand).le (u.div v (by norm_num)) (by decide)

theorem Params.rank (h : Params L r a d) :
    50*changeWidth (bulk (2^d))*(r:ℝ) ≤ 1 := by
  have v := h.box.smallConst (by norm_num : (0:ℝ) ≤ 50) (by norm_num)
  have w := h.box.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have u := toPower (up2 r a (by positivity) (by exact_mod_cast h.bits)) h.ten (by
    have := h.large;unfold grade at this;omega)
  exact ((v.mul (h.box.upWidth.add (w.mul h.box.upBand))).mul u).leOne (by decide)

theorem Params.t5 (h : Params L r a d) : Up (2^d:ℕ) (transitionPrice 5) 1 :=
  toPower upT5 h.ten (by have := h.large;unfold grade at this;omega)

theorem Params.moment (h : Params L r a d) :
    expense (length L a) r * rad (bulk (2^d)) ≤ (2:ℝ)^(grade L a)/(((2^d:ℕ):ℝ)^2) := by
  have hv := (costPower (L:=L+a+2) h.bits).le (down2Pow (grade L a))
    (by unfold grade;omega)
  rw [length,rad,bulk,Nat.cast_pow,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hv (by positivity)

theorem Params.transfer (h : Params L r a d) :
    let z := (2:ℕ)^d
    plain numericRates (bulk z) (fineIndex z) (thread z) (Opposite.threshold z)
      (Opposite.sieve z) (height z)
      ≤ ((2:ℝ)^(grade L a)/(z:ℝ)^2) * switchWindow (band (bulk z)) := by
  intro z
  have hp : 1 ≤ (2:ℝ)^(grade L a) := one_le_pow₀ (by norm_num)
  have hv := (downOne h.box.base).div ((upBase h.box.base).pow 2) (by
    have := basePos h.box.base;positivity)
  have hh := (upPlain h.box h.t5).le (hv.mul h.box.downWindow) (by decide)
  exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp
    (by positivity)) h.box.downWindow.pos.le)

#print axioms Params.box
#print axioms Params.rank
#print axioms Params.moment
#print axioms Params.transfer

end EHReflect.Resolution.Speed
