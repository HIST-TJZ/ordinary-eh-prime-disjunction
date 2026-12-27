import EHReflect.TowerJets

/-! Base rate, gain, and profile costs using powers of two only. -/
noncomputable section
namespace EHReflect.Resolution.Tower
open Path Arithmetic Limit Short

variable {x y : ℝ} {a b : ℤ}

theorem Up.squareCost (u : Up 2 x a) : Up 2 (sqConst x) (20+2*a) := by
  have h := (up2 484 9 (by norm_num) (by norm_num)).mul u
  exact ((up2 4 2 (by norm_num) (by norm_num)).mul (h.pow 2)).raise (by omega)

theorem upShield : Up 2 shieldPrice 836 :=
  ((upOne (le_refl (2:ℝ))).peak upT4.squareCost).raise (by decide)

theorem upReverse (j : ℕ) (hj : j ≤ 3) : Up 2 (reversePrice j) 2589 := by
  have hp : Up 2 (powerPrice 6 2 j) 21 := by
    interval_cases j <;> constructor <;> norm_num [powerPrice,productPrice]
  have hf := (up2 4 2 (by norm_num) (by norm_num)).pow 6
  exact (hp.product 6 (upT6.mul hf)).raise (by decide)

theorem upEnvelope (j : ℕ) (hj : j ≤ 3) :
    Up 2 (2*envelopeRate (reversePrice j) shieldPrice) 6050 := by
  have u := (up2 3 2 (by norm_num) (by norm_num)).mul (upReverse j hj).squareCost
  have v := (up2 4 2 (by norm_num) (by norm_num)).mul upShield
  exact ((upBase (le_refl (2:ℝ))).mul ((u.add v).mul upShield)).raise (by decide)

theorem upA : Up 2 numericRates.A 6050 := by
  have h := (up2 4 2 (by norm_num) (by norm_num)).mul (upShield.pow 2)
  exact (upT5.squareCost.peak (h.peak ((upEnvelope 2 (by decide)).peak
    (upEnvelope 3 (by decide))))).raise (by decide)

theorem upM : Up 2 gainPrice 56 := by
  have u := upBase (le_refl (2:ℝ))
  have v := upOne (le_refl (2:ℝ))
  exact ((u.product 2 (upT2.mul (u.pow 2))).add
    (u.product 2 (upT2.mul (v.pow 2)))).raise (by decide)

theorem downWidth (j : ℕ) : Down 2 (Four.width j) (-j-4) :=
  (downDy j).div (up2 16 4 (by norm_num) (by norm_num)) (by norm_num)

theorem upApprox (j : ℕ) : Up 2 (approxPrice j) (2580+6*j) := by
  have v := upOne (le_refl (2:ℝ))
  exact (v.product 6 (upT6.mul ((downWidth j).inv.pow 6))).raise (by omega)

#print axioms upA
#print axioms upM
#print axioms upApprox

end EHReflect.Resolution.Tower
