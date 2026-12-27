import EHReflect.SpeedBill
import EHReflect.SpeedSize

/-! Explicit derivative cost of the coarse fourth moment and the new fine-width budget. -/
noncomputable section
namespace EHReflect.Resolution.Speed
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {z : ℕ} {ρ x : ℝ}

theorem upStart (h : Box z ρ) (hx : Up z x 641) : Up z (startCost x) 2583 := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 144) (by norm_num)
  have hu := h.smallConst (by norm_num : (0:ℝ) ≤ 16) (by norm_num)
  exact ((hv.mul (hx.pow 4)).mul (hu.pow 18)).raise (by decide)

theorem upRun (h : Box z ρ) (hx : Up z x 641) (k : ℕ) :
    Up z (fourthRun x k) (2583+2*k) := by
  induction k with
  | zero =>
    have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 144) (by norm_num)
    exact (hv.mul (hx.pow 4)).raise (by decide)
  | succ k ih =>
    have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 36) (by norm_num)
    exact ((upStart h hx).add (hv.mul ih)).raise (by omega)

theorem upPeak (h : Box z ρ) (hx : Up z x 641) : Up z (fourthPeak x) 2594 := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 18) (by norm_num)
  exact ((upStart h hx).add (hv.mul (upRun h hx 4))).raise (by decide)

theorem upperCost (h : Box z ρ) (ht : Up z (transitionPrice 5) 1) :
    Up z (envelope numericRates.A (width (bulk z)) (Opposite.sieve z)) 3697 := by
  have hu : Up z (slope (width (bulk z))) 641 :=
    (ht.mul (((upOne h.base).div h.downWidth).pow 5)).raise (by decide)
  exact (((h.rate.div (downSieve h)).mul (upPeak h hu)).add (upOne h.base)).raise (by decide)

theorem upFine (h : Box z ρ) :
    Up z (height z*(oddCost numericRates.A*rad (fineIndex z)^32)) (-1031) :=
  ((upHeight h).mul (h.odd.mul ((h.upRad 176).pow 32))).raise (by decide)

theorem upHigh (h : Box z ρ) (ht : Up z (transitionPrice 5) 1) :
    Up z ((384/height z)*envelope numericRates.A (width (bulk z)) (Opposite.sieve z)) (-902) := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 384) (by norm_num)
  exact ((hv.div (downHeight h)).mul (upperCost h ht)).raise (by decide)

theorem upBill (h : Box z ρ) (ht : Up z (transitionPrice 5) 1) :
    Up z (bill numericRates (bulk z) (fineIndex z) (Opposite.threshold z)
      (Opposite.sieve z) (height z)) (-901) :=
  ((((upSmall h).add (upWide h)).add (upFine h)).add (upHigh h ht)).raise (by decide)

theorem upPlain (h : Box z ρ) (ht : Up z (transitionPrice 5) 1) :
    Up z (plain numericRates (bulk z) (fineIndex z) (thread z)
      (Opposite.threshold z) (Opposite.sieve z) (height z)) (-118) := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have hx := (h.rate.div h.downWidth).mul (hv.mul (h.upRad 250))
  have hy := ((h.downRad 250).pow 3).inv.mul (upBill h ht)
  exact (hx.add hy).raise (by decide)

#print axioms upPeak
#print axioms upperCost
#print axioms upFine
#print axioms upBill
#print axioms upPlain

end EHReflect.Resolution.Speed
