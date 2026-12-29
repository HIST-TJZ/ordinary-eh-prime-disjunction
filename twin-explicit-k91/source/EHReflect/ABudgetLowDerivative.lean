import EHReflect.ABudgetJetProved
import EHReflect.ABudgetLowCover
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology Set Leibniz Interval
theorem leftDerivativeLow (k : ℕ) (hk : k ≤ 2) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    |D k Real.smoothTransition x| ≤ (lowCap k:ℝ) := by
  rw [transition_qForm k (by omega) x]
  have hleft (j : ℕ) (hj : j ≤ 5) : atomPoly j x = leftAtom j x := by
    by_cases hz : x = 0
    · rw [leftAtom,if_pos hz]
      exact atomPoly_nonpos j hj x (by linarith)
    · rw [leftAtom,if_neg hz]
      exact atomPoly_form j hj x (lt_of_le_of_ne hx0 (Ne.symm hz))
  have hright (j : ℕ) (hj : j ≤ 5) : atomPoly j (1-x) = atomForm j (1-x)⁻¹ :=
    atomPoly_form j hj _ (by linarith)
  have hh := leftLowCover x hx0 hx1 k hk
  -- qForm only uses derivatives through the chosen finite order.
  interval_cases k <;> simp only [qForm,q0,q1,q2,q3,q4,q5,qNext,Interval.den] at hh ⊢ <;>
    simpa only [hleft 0 (by decide),hleft 1 (by decide),hleft 2 (by decide),
      hleft 3 (by decide),hleft 4 (by decide),hleft 5 (by decide),
      hright 0 (by decide),hright 1 (by decide),hright 2 (by decide),
      hright 3 (by decide),hright 4 (by decide),hright 5 (by decide)] using hh

theorem allDerivativeLow (k : ℕ) (hk : k ≤ 2) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |D k Real.smoothTransition x| ≤ (lowCap k:ℝ) := by
  by_cases h : x ≤ 1/2
  · exact leftDerivativeLow k hk x hx.1 h
  cases k with
  | zero =>
    change |Real.smoothTransition x| ≤ (lowCap 0:ℝ)
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact (Real.smoothTransition.le_one x).trans (by norm_num [lowCap])
  | succ n =>
    rw [transition_reflected n x,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact leftDerivativeLow (n+1) hk (1-x) (by linarith only [hx.2])
      (by linarith only [le_of_not_ge h])

theorem firstDerivative3 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |D 1 Real.smoothTransition x|≤3 := by
  simpa [lowCap] using allDerivativeLow 1 (by decide) x hx
theorem secondDerivative13 (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |D 2 Real.smoothTransition x|≤13 := by
  simpa [lowCap] using allDerivativeLow 2 (by decide) x hx
#print axioms firstDerivative3
#print axioms secondDerivative13
end EHReflect.Resolution.ABudget
