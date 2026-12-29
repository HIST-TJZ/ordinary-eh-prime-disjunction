import EHReflect.YoungSchedule

/-! Pay the three independent contributions, then the omitted faces. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Weighted Separate Leibniz

variable {m z I p u w q L r a i n : ℕ} {ρ : ℝ}

theorem Schedule.clipped (h : Schedule m z I p u w q) :
    Up 2 (6*(Four.dy u / width (2^m))^2 * newRates.thirdCost (2^m))
      (-(q:ℤ)-50*(z:ℤ)-10) := by
  have hv := up2 6 3 (by norm_num) (by norm_num)
  exact ((hv.mul (((upDy u).div (deep m)).pow 2)).mul (thirdHi m)).raise
    (by have := h.tiny;norm_num only [Nat.cast_ofNat];omega)

theorem Schedule.oddPrice (h : Schedule m z I p u w q) :
    Up 2 (2^w*(charge*(oddCost newRates.A*width (2^p)))) (-(q:ℤ)-50*(z:ℤ)-10) :=
  ((up2Pow w).mul (Balance.upCharge.mul (oddHi.mul (wide p)))).raise
    (by have := h.odd;omega)

theorem Schedule.highPrice (h : Schedule m z I p u w q) :
    Up 2 ((2/2^w)*major newRates.A (width (2^m)) (Weighted.sieve u))
      (-(q:ℤ)-50*(z:ℤ)-10) := by
  have hv := up2 2 1 (by norm_num) (by norm_num)
  exact ((hv.div (down2Pow w)).mul (fourthRate m u)).raise (by have := h.square;omega)

theorem Schedule.front (h : Schedule m z I p u w q) :
    Up 2 (price newRates (2^m) (2^p) (Four.dy u) (Four.dy u) (Weighted.sieve u) (2^w))
      (-(q:ℤ)-50*(z:ℤ)-7) := by
  exact ((faceRate m h.limit).add (h.clipped.add (h.oddPrice.add h.highPrice))).raise (by have := h.face;omega)

theorem Schedule.payment (h : Schedule m z I p u w q) :
    price newRates (2^m) (2^p) (Four.dy u) (Four.dy u) (Weighted.sieve u) (2^w) ≤
       Four.dy (q+1) * switchWindow (band (2^z)) :=
  h.front.le ((downDy (q+1)).mul (switch h.window)) (by omega)


#print axioms Schedule.clipped
#print axioms Schedule.oddPrice
#print axioms Schedule.highPrice
#print axioms Schedule.front
#print axioms Schedule.payment

end EHReflect.Resolution.Quadratic
