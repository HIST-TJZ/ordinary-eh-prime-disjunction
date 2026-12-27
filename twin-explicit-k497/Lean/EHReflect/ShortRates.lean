import EHReflect.ShortEvidence

/-! Propagate the low-order constant through both rank-three and endpoint estimates. -/
noncomputable section
namespace EHReflect.Resolution.ShortShift
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Moments SizedLimit Path Tower Tilt Weighted Separate Leibniz

variable {t : ℕ}

theorem rate : Up 2 prices.A 33 := by
  change Up 2 amount 33
  constructor <;> norm_num [amount]

theorem budgetMax : Up 2 (Completion.budget prices.A) 56 :=
  ((up2 5760000 23 (by norm_num) (by norm_num)).mul rate).raise (by decide)

theorem oddMax : Up 2 (oddCost prices.A) 73 := by
  have h := (up2 16 4 (by norm_num) (by norm_num)).mul ((up2 6 3 (by norm_num) (by norm_num)).pow 4)
  exact (h.mul budgetMax).raise (by decide)


theorem faceMax (m : ℕ) (ht : t ≤ 16777216) :
    Up 2 (Support.faceCost (prices.A/width (2^m)) (Four.dy t)) (85+64*(m:ℤ)-t) := by
  have hB := rate.div (deep m)
  have h₁ := up2 3 2 (by norm_num) (by norm_num)
  have h₂ := upBase (le_refl (2:ℝ))
  have h₃ := (hB.mul (h₂.mul (upDy t))).mul (h₁.mul ((logarithm ht).pow 2))
  exact ((hB.mul (h₁.mul (upDy t))).add h₃).raise (by
    norm_num only [Nat.cast_ofNat];omega)

theorem fourthMax (m u : ℕ) : Up 2 (major prices.A (width (2^m)) (Weighted.sieve u))
    (283+(u:ℤ)+64*m) := by
  have hu := (upPeak up5).mul ((upOne le_rfl).div (deep m))
  exact (((rate.div (sieveLo u)).mul hu).add (upOne le_rfl)).raise (by omega)



#print axioms rate
#print axioms budgetMax
#print axioms oddMax
#print axioms faceMax
#print axioms fourthMax

end EHReflect.Resolution.ShortShift
