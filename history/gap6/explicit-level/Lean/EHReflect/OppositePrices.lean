import EHReflect.OppositeSize
import EHReflect.OppositeBudget

/-! All estimates are polynomial in z. Signed envelopes track both reciprocal widths. -/
noncomputable section
namespace EHReflect.Resolution.Opposite
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments

variable {z : ℕ} {ρ : ℝ}

theorem upSmall (h : Box z ρ) :
    Up z (6*(threshold z/width (bulk z))^2*numericRates.thirdCost (bulk z)) (-1808) := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
  exact ((v.mul (((h.upRad 1100).div h.downWidth).pow 2)).mul h.third).raise (by decide)

theorem upSieve (h : Box z ρ) : Up z (sieve z) (-1100) := by
  refine ⟨h.base,(downSieve h).pos.le,?_⟩
  exact (div_le_self (h.downRad 1100).pos.le (by norm_num : (1:ℝ) ≤ 400)).trans
    (h.upRad 1100).hi

theorem upWide (h : Box z ρ) :
    Up z ((4*sieve z)*(numericRates.A/width (bulk z)+1)) (-969) := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  exact ((v.mul (upSieve h)).mul
    ((h.rate.div h.downWidth).add (upOne h.base))).raise (by decide)

theorem upFine (h : Box z ρ) :
    Up z (height z*(oddCost numericRates.A*rad (fineIndex z))) (-2999) :=
  ((upHeight h).mul (h.odd.mul (h.upRad 25000))).raise (by decide)

theorem upTotal (h : Box z ρ) :
    Up z (Tilt.total numericRates.A (threshold z) (sieve z) 16) 18720 := by
  have ha := h.rate.div (downSieve h)
  have hc := h.smallConst (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hd := (h.downRad 1100).div hc (by norm_num)
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ (16:ℕ)) (by norm_num)
  exact ((ha.mul (hv.mul (((upOne h.base).div hd).pow 16))).add (upOne h.base)).raise (by decide)

theorem upHigh (h : Box z ρ) :
    Up z ((384/height z)*Tilt.total numericRates.A (threshold z) (sieve z) 16) (-3279) := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 384) (by norm_num)
  exact ((hv.div (downHeight h)).mul (upTotal h)).raise (by decide)

theorem upBill (h : Box z ρ) :
    Up z (bill numericRates (bulk z) (fineIndex z) (threshold z) (sieve z) (height z)) (-966) :=
  ((((upSmall h).add (upWide h)).add (upFine h)).add (upHigh h)).raise (by decide)

theorem upPlain (h : Box z ρ) :
    Up z (plain numericRates (bulk z) (fineIndex z) (thread z)
      (threshold z) (sieve z) (height z)) (-118) := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have hx := (h.rate.div h.downWidth).mul (hv.mul (h.upRad 250))
  have hy := ((h.downRad 250).pow 3).inv.mul (upBill h)
  exact (hx.add hy).raise (by decide)

theorem budget (h : Box z ρ) :
    Budget numericRates ρ (bulk z) (fineIndex z) (thread z) (threshold z) (sieve z) (height z) := by
  have c := h.smallConst (by norm_num : (0:ℝ) ≤ 64) (by norm_num)
  have hw := (upPosition h).le (h.downRad 1100) (by decide)
  rw [lastWidth] at hw
  exact ⟨h.bulkGe,fineGe h,(h.downRad 250).pos,(h.upRad 250).leOne (by decide),
    (h.downRad 1100).pos,(h.upRad 1100).le ((downOne h.base).div c (by norm_num)) (by decide),
    hw,(downSieve h).pos,sieveSmall h,(downHeight h).pos,h.change,h.mass,
    (upPlain h).le (h.space.mul h.downWindow) (by decide)⟩

#print axioms upTotal
#print axioms upBill
#print axioms upPlain
#print axioms budget

end EHReflect.Resolution.Opposite
