import EHReflect.FoldLedger

/-! Binary bounds for the two windows. Only the interior cost involves the grade. -/
noncomputable section
namespace EHReflect.Resolution.Contraction
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Leibniz

variable {m z I p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Book.clipped (h : Book m z I p t u w G q) :
    Up 2 (6*(Four.dy u / width (2^m))^2 * newRates.thirdCost (2^m))
      (-(q:ℤ)-50*(z:ℤ)-t-10) := by
  have hv := up2 6 3 (by norm_num) (by norm_num)
  exact ((hv.mul (((upDy u).div (deep m)).pow 2)).mul (thirdHi m)).raise
    (by have := h.tiny;norm_num only [Nat.cast_ofNat];omega)

theorem Book.oddPrice (h : Book m z I p t u w G q) :
    Up 2 (2^w*(charge*(oddCost newRates.A*width (2^p)))) (-(q:ℤ)-50*(z:ℤ)-t-10) :=
  ((up2Pow w).mul (Balance.upCharge.mul (oddHi.mul (wide p)))).raise
    (by have := h.odd;omega)

theorem Book.highPrice (h : Book m z I p t u w G q) :
    Up 2 ((48/2^w)*major newRates.A (width (2^m)) (Weighted.sieve u))
      (-(q:ℤ)-50*(z:ℤ)-10) := by
  have hv := up2 48 6 (by norm_num) (by norm_num)
  exact ((hv.div (down2Pow w)).mul (fourthRate m u)).raise (by have := h.square;omega)

theorem Book.front (h : Book m z I p t u w G q) :
    Up 2 (net newRates (2^m) (2^p) (Four.dy t) (Four.dy u) (Weighted.sieve u) (2^w))
      (-(q:ℤ)-50*(z:ℤ)-7) := by
  have h₁ := ((upOne le_rfl).div (downDy t)).mul (h.clipped.add h.oddPrice)
  exact ((faceRate m h.limit).add (h₁.add h.highPrice)).raise (by have := h.face;omega)

theorem Book.payment (h : Book m z I p t u w G q) :
    net newRates (2^m) (2^p) (Four.dy t) (Four.dy u) (Weighted.sieve u) (2^w) ≤
       Four.dy (q+1) * switchWindow (band (2^z)) :=
  h.front.le ((downDy (q+1)).mul (switch h.window)) (by omega)

theorem Book.moment (h : Book m z I p t u w G q) (hg : Up 2 (i:ℝ) G) :
    4*(i:ℝ)^4*Completion.budget newRates.A*charge*((band (2^z))^2/width (2^m)) +
      4*Completion.budget newRates.A*charge^2*(Four.dy I)^2 ≤ Four.dy (q+1) := by
  have hv := ((((up2 4 2 (by norm_num) (by norm_num)).mul (hg.pow 4)).mul budgetHi).mul
    Balance.upCharge).mul (((bandHi z).pow 2).div (deep m))
  have hw := (((up2 4 2 (by norm_num) (by norm_num)).mul budgetHi).mul
    (Balance.upCharge.pow 2)).mul ((upDy I).pow 2)
  exact (hv.add hw).le (downDy (q+1)) (by
    have hi := h.interior;have he := h.endpoint;norm_num only [Nat.cast_ofNat];omega)

#print axioms Book.clipped
#print axioms Book.oddPrice
#print axioms Book.highPrice
#print axioms Book.front
#print axioms Book.payment
#print axioms Book.moment
end EHReflect.Resolution.Contraction
