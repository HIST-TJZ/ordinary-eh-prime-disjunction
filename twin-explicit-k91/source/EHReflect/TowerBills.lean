import EHReflect.TowerMicro

/-! Certificate obtained with no optimization or implicit choice of the test widths. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {z j k J L : ℕ} {ρ : ℝ}

theorem Box.upSmall (h : Box z ρ) :
    Up z (6*(needle z/width (bulk z))^2*numericRates.thirdCost (bulk z)) (-928) := by
  have a := h.smallConst (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
  have b := (h.upRad 660).div h.downWidth
  exact ((a.mul (b.pow 2)).mul h.third).raise (by decide)

theorem Box.upLarge (h : Box z ρ) :
    Up z (coarse (needle z)*(oddCost numericRates.A*rad (micro z))) (-999) := by
  rw [mul_left_comm]
  exact (h.odd.mul h.coarseMicro).raise (by decide)

theorem Box.payBill (h : Box z ρ) :
    plainBill numericRates (bulk z) (micro z) (thread z) (needle z) ≤
      room ρ * switchWindow (band (bulk z)) := by
  have v := h.upSmall.add h.upLarge
  have g := ((h.downRad 250).pow 3).inv.mul v
  have c := h.smallConst (by norm_num : (0:ℝ) ≤ 3) (by norm_num)
  have u := (h.rate.div h.downWidth).mul (c.mul (h.upRad 250))
  exact (u.add g).le (h.space.mul h.downWindow) (by decide)

theorem Box.ranks (h : Box z ρ) :
    RanksBudget numericRates ρ (bulk z) (micro z) (thread z) (needle z) := by
  have c := h.smallConst (by norm_num : (0:ℝ) ≤ 64) (by norm_num)
  exact ⟨h.bulkGe,microGe h.two,h.rough.pos,h.small,
    (h.downRad 250).pos,(h.upRad 250).leOne (by decide),(h.downRad 660).pos,
    (h.upRad 660).le ((downOne h.base).div c (by norm_num)) (by decide),h.lastWidth,
    h.roughBand,h.change,h.mass,h.payBill⟩

def resolution (L : ℕ) := stepIndex (carrier L)

theorem Front.certificate (h : Front j k J L) :
    Certificate numericRates (resolution L) gainPrice (fourthPrice (approxPrice k))
      j k J (bulk (carrier L)) (micro (carrier L)) (thread (carrier L)) (needle (carrier L)) :=
  ⟨h.box.ranks,stepGe h.box.two,h.box.firstStep,(stepWidth _).le,gain_numeric,
    priced_fourth (profile_numeric k),h.payFirst,h.paySecond,tailPaid h.order h.boundary⟩

theorem Front.resolves (h : Front j k J L) :
    StandardProblem.FixedResult (thresholdAt (resolution L)) :=
  thresholdAt_result explicitCosts (h.certificate.refutes Arithmetic.Label anchor)

#print axioms Box.ranks
#print axioms Front.certificate
#print axioms Front.resolves

end EHReflect.Resolution.Tower
