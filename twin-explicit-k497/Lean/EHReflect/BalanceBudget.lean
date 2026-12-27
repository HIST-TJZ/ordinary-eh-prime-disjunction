import EHReflect.BalanceFace

/-! Quantify the three losses and the normalization by the actual switching window. -/
noncomputable section
namespace EHReflect.Resolution.Balance
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Tilt Path

variable {z L r a d : ℕ} {ρ : ℝ}

theorem upper (h : Box z ρ) (ht : Up z (fourthPeak (transitionPrice 5)) 1) :
    Up z (Support.bound numericRates.A (width (bulk z)) (cutoff z)) 522 := by
  have hu := ht.mul ((upOne h.base).div h.downWidth)
  exact (((h.rate.div (downSieve h)).mul hu).add (upOne h.base)).raise (by decide)

theorem tiny_cost (h : Box z ρ) :
    Up z (6*(threshold z/width (bulk z))^2*numericRates.thirdCost (bulk z)) (-388) := by
  have v := h.smallConst (by norm_num : (0:ℝ) ≤ 6) (by norm_num)
  exact ((v.mul (((h.upRad 390).div h.downWidth).pow 2)).mul h.third).raise (by decide)

theorem fine (h : Box z ρ) (hc : Up z charge 1) :
    Up z (height z*(charge*(oddCost numericRates.A*width (fineIndex z)))) (-378) := by
  rw [← lastWidth]
  exact ((upHeight h).mul (hc.mul (h.odd.mul (upPosition h)))).raise (by decide)

theorem high_cost (h : Box z ρ) (ht : Up z (fourthPeak (transitionPrice 5)) 1) :
    Up z ((48/height z)*Support.bound numericRates.A (width (bulk z)) (cutoff z)) (-121) := by
  have hv := h.smallConst (by norm_num : (0:ℝ) ≤ 48) (by norm_num)
  exact ((hv.div (downHeight h)).mul (upper h ht)).raise (by decide)

theorem full (h : Box z ρ) (hc : Up z charge 1) (ht : Up z (fourthPeak (transitionPrice 5)) 1) :
    Up z (Balance.total numericRates (bulk z) (fineIndex z) (thread z)
      (threshold z) (cutoff z) (height z)) (-117) := by
  have h₁ := ((upOne h.base).div (h.downRad 258)).mul ((tiny_cost h).add (fine h hc))
  exact ((face h).add (h₁.add (high_cost h ht))).raise (by decide)

theorem pay (h : Good L r a d) :
    let z := (2:ℕ)^d
    Balance.total numericRates (bulk z) (fineIndex z) (thread z) (threshold z)
      (cutoff z) (height z) ≤ ((2:ℝ)^(6130:ℕ)/(z:ℝ)^14) * switchWindow (Path.band (bulk z)) := by
  intro z
  have hp : 1 ≤ (2:ℝ)^(6130:ℕ) := one_le_pow₀ (by norm_num)
  have hv := (downOne h.box.base).div ((upBase h.box.base).pow 14) (by
    have := basePos h.box.base;positivity)
  have hh := (full h.box h.small h.peak).le (hv.mul h.box.downWindow) (by decide)
  exact hh.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp
    (by positivity)) h.box.downWindow.pos.le)

#print axioms upper
#print axioms full
#print axioms pay

end EHReflect.Resolution.Balance
