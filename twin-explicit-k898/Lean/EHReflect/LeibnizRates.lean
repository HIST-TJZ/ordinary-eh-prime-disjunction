import EHReflect.LeibnizCosts

/-! Numerical cost of the common family of actual prime boards. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Arithmetic Short Limit Path Moments

theorem up4 : Up 2 (quotCap 4) 23 := by constructor <;> norm_num [quotCap]
theorem up5 : Up 2 (quotCap 5) 31 := by constructor <;> norm_num [quotCap]
theorem up6 : Up 2 (quotCap 6) 38 := by constructor <;> norm_num [quotCap]

theorem shieldHi : Up 2 shieldCost 66 :=
  ((upOne (le_refl (2:ℝ))).peak up4.squareCost).raise (by decide)

theorem reverseHi (j : ℕ) (hj : j ≤ 3) : Up 2 (revPrice j) 77 := by
  have hp : Up 2 (powerPrice 6 2 j) 21 := by
    interval_cases j <;> constructor <;> norm_num [powerPrice,productPrice]
  have hf := (up2 4 2 (by norm_num) (by norm_num)).pow 6
  exact (hp.product 6 (up6.mul hf)).raise (by decide)

theorem envelopeBound (j : ℕ) (hj : j ≤ 3) :
    Up 2 (2*envelopeRate (revPrice j) shieldCost) 244 := by
  have u := (up2 3 2 (by norm_num) (by norm_num)).mul (reverseHi j hj).squareCost
  have v := (up2 4 2 (by norm_num) (by norm_num)).mul shieldHi
  exact ((upBase (le_refl (2:ℝ))).mul ((u.add v).mul shieldHi)).raise (by decide)

theorem rateBound : Up 2 newRates.A 244 := by
  have h := (up2 4 2 (by norm_num) (by norm_num)).mul (shieldHi.pow 2)
  exact (up5.squareCost.peak (h.peak ((envelopeBound 2 (by decide)).peak
    (envelopeBound 3 (by decide))))).raise (by decide)

theorem budgetHi : Up 2 (Completion.budget newRates.A) 267 :=
  ((up2 5760000 23 (by norm_num) (by norm_num)).mul rateBound).raise (by decide)

theorem oddHi : Up 2 (oddCost newRates.A) 284 := by
  have h := (up2 16 4 (by norm_num) (by norm_num)).mul ((up2 6 3 (by norm_num) (by norm_num)).pow 4)
  exact (h.mul budgetHi).raise (by decide)


#print axioms up4
#print axioms up5
#print axioms up6
#print axioms shieldHi
#print axioms reverseHi
#print axioms envelopeBound
#print axioms rateBound
#print axioms budgetHi
#print axioms oddHi

end EHReflect.Resolution.Leibniz
