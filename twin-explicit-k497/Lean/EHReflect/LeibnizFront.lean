import EHReflect.LeibnizNet

/-! Bound all three front terms with one family of rates. -/
noncomputable section
namespace EHReflect.Resolution.Leibniz
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Weighted

variable {x : ℝ} {t : ℕ}
theorem upStart (hx : Up 2 x 31) : Up 2 (startCost x) 204 := by
  have hv := up2 144 8 (by norm_num) (by norm_num)
  have hu := up2 16 4 (by norm_num) (by norm_num)
  exact ((hv.mul (hx.pow 4)).mul (hu.pow 18)).raise (by decide)

theorem upRun (hx : Up 2 x 31) (k : ℕ) :
    Up 2 (fourthRun x k) (204+7*k) := by
  induction k with
  | zero =>
    have hv := up2 144 8 (by norm_num) (by norm_num)
    exact (hv.mul (hx.pow 4)).raise (by decide)
  | succ k ih =>
    have hv := up2 36 6 (by norm_num) (by norm_num)
    exact ((upStart hx).add (hv.mul ih)).raise (by omega)

theorem upPeak (hx : Up 2 x 31) : Up 2 (fourthPeak x) 240 := by
  have hv := up2 18 5 (by norm_num) (by norm_num)
  exact ((upStart hx).add (hv.mul (upRun hx 4))).raise (by decide)

theorem thirdHi (m : ℕ) : Up 2 (newRates.thirdCost (2^m)) (159+64*(m:ℤ)) := by
  have u := (downOne (le_refl (2:ℝ))).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num)
  have h := ((up2 3 2 (by norm_num) (by norm_num)).mul (up5.squareCost.div (deep m))).mul
    ((shieldHi.div u).mul (up2 4 2 (by norm_num) (by norm_num)))
  exact (h.add (upOne le_rfl)).raise (by norm_num only [Nat.cast_ofNat];omega)

theorem faceRate (m : ℕ) (ht : t ≤ 16777216) :
    Up 2 (Support.faceCost (newRates.A/width (2^m)) (Four.dy t)) (296+64*(m:ℤ)-t) := by
  have hB := rateBound.div (deep m)
  have h₁ := up2 3 2 (by norm_num) (by norm_num)
  have h₂ := upBase (le_refl (2:ℝ))
  have h₃ := (hB.mul (h₂.mul (upDy t))).mul (h₁.mul ((logarithm ht).pow 2))
  exact ((hB.mul (h₁.mul (upDy t))).add h₃).raise (by
    norm_num only [Nat.cast_ofNat];omega)

theorem fourthRate (m u : ℕ) : Up 2 (major newRates.A (width (2^m)) (Weighted.sieve u))
    (494+(u:ℤ)+64*m) := by
  have hu := (upPeak up5).mul ((upOne le_rfl).div (deep m))
  exact (((rateBound.div (sieveLo u)).mul hu).add (upOne le_rfl)).raise (by omega)


#print axioms upStart
#print axioms upRun
#print axioms upPeak
#print axioms thirdHi
#print axioms faceRate
#print axioms fourthRate

end EHReflect.Resolution.Leibniz
