import EHReflect.WeightRad

/-! A binary budget for the genuine third column, product cutoff and its logarithmic face. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

variable {m p t u w G q L r a i n : ℕ} {ρ : ℝ}

theorem third (m : ℕ) : Up 2 (numericRates.thirdCost (2^m)) (2961+64*(m:ℤ)) := by
  have u := (downOne (le_refl (2:ℝ))).div (up2 64 6 (by norm_num) (by norm_num)) (by norm_num)
  have h := ((up2 3 2 (by norm_num) (by norm_num)).mul (upT5.squareCost.div (deep m))).mul
    ((upShield.div u).mul (up2 4 2 (by norm_num) (by norm_num)))
  exact (h.add (upOne le_rfl)).raise (by norm_num only [Nat.cast_ofNat];omega)

theorem logarithm (h : t ≤ 16777216) : Up 2 (Real.log (1/Four.dy t)) 24 := by
  have hx := log_inv_nn (Four.dy_pos t) (Four.dy_le t)
  refine ⟨le_rfl,hx,?_⟩
  rw [Four.dy,one_div,one_div,inv_pow,inv_inv,Real.log_pow]
  have hv : (t:ℝ) ≤ 16777216 := by exact_mod_cast h
  have hu : Real.log 2 ≤ 1 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hu).trans (hv.trans (by norm_num))

theorem faceHi (m : ℕ) (ht : t ≤ 16777216) :
    Up 2 (Support.faceCost (numericRates.A/width (2^m)) (Four.dy t)) (6102+64*(m:ℤ)-t) := by
  have hB := upA.div (deep m)
  have h₁ := up2 3 2 (by norm_num) (by norm_num)
  have h₂ := upBase (le_refl (2:ℝ))
  have h₃ := (hB.mul (h₂.mul (upDy t))).mul (h₁.mul ((logarithm ht).pow 2))
  exact ((hB.mul (h₁.mul (upDy t))).add h₃).raise (by
    norm_num only [Nat.cast_ofNat];omega)

theorem fourthHi (m u : ℕ) : Up 2 (Support.bound numericRates.A (width (2^m)) (sieve u))
    (10365+(u:ℤ)+64*m) := by
  have hu := (Support.upPeak upT5).mul ((upOne le_rfl).div (deep m))
  exact (((upA.div (sieveLo u)).mul hu).add (upOne le_rfl)).raise (by omega)

#print axioms third
#print axioms logarithm
#print axioms faceHi
#print axioms fourthHi
end EHReflect.Resolution.Weighted
