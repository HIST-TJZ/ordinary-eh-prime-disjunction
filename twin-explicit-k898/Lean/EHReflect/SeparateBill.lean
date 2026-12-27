import EHReflect.SeparateLedger

/-! Binary bounds for the two windows. Only the interior cost involves the grade. -/
noncomputable section
namespace EHReflect.Resolution.Separate
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted

variable {m z I p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem Ledger.clipped (h : Ledger m z I p t u w G q) :
    Up 2 (6*(Four.dy u / width (2^m))^2 * numericRates.thirdCost (2^m))
      (-(q:ℤ)-50*(z:ℤ)-t-10) := by
  have hv := up2 6 3 (by norm_num) (by norm_num)
  exact ((hv.mul (((upDy u).div (deep m)).pow 2)).mul (third m)).raise
    (by have := h.tiny;norm_num only [Nat.cast_ofNat];omega)

theorem Ledger.oddPrice (h : Ledger m z I p t u w G q) :
    Up 2 (2^w*(charge*(oddCost numericRates.A*width (2^p)))) (-(q:ℤ)-50*(z:ℤ)-t-10) :=
  ((up2Pow w).mul (Balance.upCharge.mul (upOdd.mul (wide p)))).raise
    (by have := h.odd;omega)

theorem Ledger.highPrice (h : Ledger m z I p t u w G q) :
    Up 2 ((48/2^w)*Support.bound numericRates.A (width (2^m)) (Weighted.sieve u))
      (-(q:ℤ)-50*(z:ℤ)-10) := by
  have hv := up2 48 6 (by norm_num) (by norm_num)
  exact ((hv.div (down2Pow w)).mul (fourthHi m u)).raise (by have := h.square;omega)

theorem Ledger.front (h : Ledger m z I p t u w G q) :
    Up 2 (Balance.total numericRates (2^m) (2^p) (Four.dy t) (Four.dy u) (Weighted.sieve u) (2^w))
      (-(q:ℤ)-50*(z:ℤ)-7) := by
  have h₁ := ((upOne le_rfl).div (downDy t)).mul (h.clipped.add h.oddPrice)
  exact ((faceHi m h.limit).add (h₁.add h.highPrice)).raise (by have := h.face;omega)

theorem Ledger.payment (h : Ledger m z I p t u w G q) :
    Balance.total numericRates (2^m) (2^p) (Four.dy t) (Four.dy u) (Weighted.sieve u) (2^w) ≤
       Four.dy (q+1) * switchWindow (band (2^z)) :=
  h.front.le ((downDy (q+1)).mul (switch h.window)) (by omega)

theorem Ledger.moment (h : Ledger m z I p t u w G q) (hg : Up 2 (i:ℝ) G) :
    4*(i:ℝ)^4*Completion.budget numericRates.A*charge*((band (2^z))^2/width (2^m)) +
      128*Completion.budget numericRates.A*charge*Four.dy I ≤ Four.dy (q+1) := by
  have hv := ((((up2 4 2 (by norm_num) (by norm_num)).mul (hg.pow 4)).mul upBudget).mul
    Balance.upCharge).mul (((bandHi z).pow 2).div (deep m))
  have hw := (((up2 128 7 (by norm_num) (by norm_num)).mul upBudget).mul
    Balance.upCharge).mul (upDy I)
  exact (hv.add hw).le (downDy (q+1)) (by
    have hi := h.interior;have he := h.endpoint;norm_num only [Nat.cast_ofNat];omega)

#print axioms Ledger.clipped
#print axioms Ledger.oddPrice
#print axioms Ledger.highPrice
#print axioms Ledger.front
#print axioms Ledger.payment
#print axioms Ledger.moment
end EHReflect.Resolution.Separate
