import EHReflect.SharpBase

/-! Pay the polynomial degree only on the interior term, which has 36 powers of decay. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path Moments Tower Tilt Geo
open Balance (upCharge)

variable {L r a d z : ℕ} {ρ : ℝ}

theorem Good.small (h : Good L r a d) : Up (2^d:ℕ) charge 1 :=
  toPower upCharge h.ten (by have := h.large;omega)

theorem Good.peak (h : Good L r a d) :
    Up (2^d:ℕ) (fourthPeak (transitionPrice 5)) 1 :=
  toPower (Support.upPeak upT5) h.ten (by have := h.large;omega)

theorem Good.moment (h : Good L r a d) :
    16*((4*Speed.length L a*r:ℕ):ℝ)^4*Completion.budget numericRates.A*charge*
      rad (bulk (2^d))^36 + 2500*Completion.budget numericRates.A*charge*
      rad (bulk (2^d))^7 ≤ (2:ℝ)^(6130:ℕ)/(((2^d:ℕ):ℝ)^14) := by
  have hu := (up2 4 2 (by norm_num) (by norm_num)).mul (orderBound (L+a+2))
  have hv := hu.mul (up2 r a (by positivity) (by exact_mod_cast h.bits))
  have hw := (upOne (le_refl (2:ℝ))).div ((down2Pow d).pow 2)
  have hi := ((((up2 16 4 (by norm_num) (by norm_num)).mul (hv.pow 4)).mul
    upBudget).mul upCharge).mul (hw.pow 36)
  have he := (((up2 2500 12 (by norm_num) (by norm_num)).mul upBudget).mul upCharge).mul
    (hw.pow 7)
  have hx := (down2Pow 6130).div ((up2Pow d).pow 14) (by positivity)
  rw [Speed.length,rad,bulk]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  exact (hi.add he).le hx (by have hg := h.large;have hv := h.cover;have hz := h.bitsCost;norm_num only [Nat.cast_ofNat];omega)

#print axioms Good.small
#print axioms Good.peak
#print axioms Good.moment
end EHReflect.Resolution.Sharp
