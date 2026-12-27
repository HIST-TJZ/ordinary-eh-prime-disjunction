import EHReflect.QuantJet

/-! The same elementary glue used by the standard library transition.
Its derivatives have elementary factorial majorants including the junction. -/
noncomputable section
namespace EHReflect.Resolution
open Set Polynomial

def atom (k : ℕ) (x : ℝ) := (x⁻¹)^k * expNegInvGlue x
def atomPrice : ℕ → ℕ → ℝ
  | 0, k => k.factorial
  | n+1, k => k.factorial + (atomPrice n (k+2) + atomPrice n (k+1)*k)

theorem atom_zero : atom 0 = expNegInvGlue := by funext x; simp [atom]

theorem atom_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (atom k) (atom (k+2) x - atom (k+1) x*k) x := by
  cases k with
  | zero =>
    rw [atom_zero]
    simpa [atom] using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 x
  | succ k =>
    have h := expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (X^(k+1)) x
    simp only [derivative_X_pow_succ,eval_mul,eval_pow,eval_sub,eval_C,eval_X] at h
    convert h using 1
    unfold atom
    push_cast
    ring

theorem atom_bound (k : ℕ) (x : ℝ) : |atom k x| ≤ k.factorial := by
  unfold atom
  rcases le_or_gt x 0 with hx|hx
  · rw [expNegInvGlue.zero_of_nonpos hx,mul_zero,abs_zero]
    positivity
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < k.factorial)).mp
    (Real.pow_div_factorial_le_exp (x⁻¹) (by positivity) k)
  rw [abs_of_nonneg (mul_nonneg (by positivity) (expNegInvGlue.nonneg _)),
    expNegInvGlue,if_neg (not_le.mpr hx),Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
  exact h.trans_eq (mul_comm _ _)

theorem atom_jet (n k : ℕ) : Jet univ n (atomPrice n k) (atom k) := by
  induction n generalizing k with
  | zero =>
    refine ⟨Nat.cast_nonneg _,fun x _ => atom_bound k x,?_⟩
    exact continuous_iff_continuousAt.mpr fun x => (atom_deriv k x).continuousAt
  | succ n ih =>
    have hu := (ih (k+2)).sub ((ih (k+1)).scale (k:ℝ))
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hu
    rw [atomPrice]
    exact ⟨add_nonneg (Nat.cast_nonneg _) hu.nn,fun x _ => (atom_bound k x).trans
      (le_add_of_nonneg_right hu.nn),_,atom_deriv k,hu.mono (subset_refl _)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩

theorem glue_jet (n : ℕ) : Jet univ n (atomPrice n 0) expNegInvGlue := by
  simpa only [atom_zero] using atom_jet n 0

theorem glue_half {x : ℝ} (hx : 1/2 ≤ x) : (9:ℝ)⁻¹ ≤ expNegInvGlue x := by
  have hp : 0 < x := by linarith
  have hi : x⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have he : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  rw [expNegInvGlue,if_neg (not_le.mpr hp),Real.exp_neg]
  apply inv_anti₀ (Real.exp_pos _)
  refine (Real.exp_le_exp.mpr hi).trans ?_
  rw [show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  nlinarith [Real.exp_pos 1]

theorem glue_denom (x : ℝ) :
    |(expNegInvGlue x + expNegInvGlue (1-x))⁻¹| ≤ 9 := by
  rw [abs_of_pos (inv_pos.mpr (Real.smoothTransition.pos_denom x))]
  apply inv_le_of_inv_le₀ (by norm_num)
  rcases le_total (1/2) x with h|h
  · exact (glue_half h).trans (le_add_of_nonneg_right (expNegInvGlue.nonneg _))
  · exact (glue_half (show 1/2 ≤ 1-x by linarith)).trans
      (le_add_of_nonneg_left (expNegInvGlue.nonneg _))

#print axioms glue_jet
#print axioms glue_denom
end EHReflect.Resolution
