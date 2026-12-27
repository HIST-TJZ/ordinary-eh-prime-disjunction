import EHReflect.WeightBudget

/-! All costs are kept in powers of two, including the uniform constants and the window division. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

variable {m p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Budget.clipped (h : Budget m p t u w G q) :
    Up 2 (6*(Four.dy u / width (2^m))^2 * numericRates.thirdCost (2^m))
      (-(q:ℤ)-50*(m:ℤ)-t-10) := by
  have hv := up2 6 3 (by norm_num) (by norm_num)
  exact ((hv.mul (((upDy u).div (deep m)).pow 2)).mul (third m)).raise
    (by have := h.tiny;norm_num only [Nat.cast_ofNat];omega)

theorem Budget.oddPrice (h : Budget m p t u w G q) :
    Up 2 (2^w*(charge*(oddCost numericRates.A*width (2^p)))) (-(q:ℤ)-50*(m:ℤ)-t-10) :=
  ((up2Pow w).mul (Balance.upCharge.mul (upOdd.mul (wide p)))).raise
    (by have := h.odd;omega)

theorem Budget.highPrice (h : Budget m p t u w G q) :
    Up 2 ((48/2^w)*Support.bound numericRates.A (width (2^m)) (sieve u))
      (-(q:ℤ)-50*(m:ℤ)-10) := by
  have hv := up2 48 6 (by norm_num) (by norm_num)
  exact ((hv.div (down2Pow w)).mul (fourthHi m u)).raise (by have := h.square;omega)

theorem Budget.front (h : Budget m p t u w G q) :
    Up 2 (Balance.total numericRates (2^m) (2^p) (Four.dy t) (Four.dy u) (sieve u) (2^w))
      (-(q:ℤ)-50*(m:ℤ)-7) := by
  have h₁ := ((upOne le_rfl).div (downDy t)).mul (h.clipped.add h.oddPrice)
  exact ((faceHi m h.limit).add (h₁.add h.highPrice)).raise (by have := h.face;omega)

theorem Budget.payment (h : Budget m p t u w G q) :
    Balance.total numericRates (2^m) (2^p) (Four.dy t) (Four.dy u) (sieve u) (2^w) ≤
       Four.dy (q+1) * switchWindow (band (2^m)) :=
  h.front.le ((downDy (q+1)).mul (switch h.bulk)) (by omega)

theorem Budget.moment (h : Budget m p t u w G q) (hg : Up 2 (i:ℝ) G) :
    16*(i:ℝ)^4*Completion.budget numericRates.A*charge*rad (2^m)^36 +
      2500*Completion.budget numericRates.A*charge*rad (2^m)^7 ≤ Four.dy (q+1) := by
  have hv := ((((up2 16 4 (by norm_num) (by norm_num)).mul (hg.pow 4)).mul upBudget).mul
    Balance.upCharge).mul ((upDy m).pow 36)
  have hw := (((up2 2500 12 (by norm_num) (by norm_num)).mul upBudget).mul
    Balance.upCharge).mul ((upDy m).pow 7)
  rw [radius]
  exact (hv.add hw).le (downDy (q+1)) (by
    have hi := h.interior;have he := h.endpoint;norm_num only [Nat.cast_ofNat];omega)

#print axioms Budget.clipped
#print axioms Budget.oddPrice
#print axioms Budget.highPrice
#print axioms Budget.front
#print axioms Budget.payment
#print axioms Budget.moment
end EHReflect.Resolution.Weighted
