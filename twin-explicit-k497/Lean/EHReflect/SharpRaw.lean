import EHReflect.SharpMass

/-! Use the discrepancy only for a small additive error. Apply the slope bound on just one of the two factors. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

variable {X w : ℕ} {v B x : ℝ} {U P : Finset ℕ} {F : ℝ → ℝ}

def eps : ℝ := 1/10000

theorem harm_neg (hg : ∀ x, deriv F x ≤ 0) (v : ℝ) (X : ℕ) (P : Finset ℕ) (x : ℝ) :
    harm v X P (deriv F) x ≤ 0 :=
  sum_nonpos fun n _ => div_nonpos_of_nonpos_of_nonneg (hg _) (Nat.cast_nonneg n)

theorem split (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (hg : ∀ x, deriv F x ≤ 0)
    (hs : ∀ x, |deriv F x| ≤ 2) (hb : 660000*B ≤ v) (ht : 0 ≤ x) :
    v*|raw v P F x| ≤ (2+eps)*Short.mass X P ∧
    v*|raw v P F x| ≤ -harm v X P (deriv F) x + eps*Short.mass X P := by
  have hv' := zero_lt_one.trans_le hv
  have h₁ := raw_main (k:=0) hv hx hp he h ht
  have h₂ : |v*raw v P F x + harm v X P (deriv F) x| ≤ eps*Short.mass X P := by
    apply le_of_mul_le_mul_left _ hv'
    unfold eps
    linarith only [h₁,mul_le_mul_of_nonneg_right hb (mass_nn X P)]
  have h₃ := abs_sub (v*raw v P F x + harm v X P (deriv F) x) (harm v X P (deriv F) x)
  have h₄ := harm_le hv' ht (fun t _ => hs t) X P
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hv'] at h₃
  refine ⟨by linarith only [h₂,h₃,h₄],?_⟩
  rw [abs_of_nonpos (harm_neg hg _ _ _ _)] at h₃
  linarith only [h₂,h₃]

def debit (v : ℝ) (X : ℕ) (P : Finset ℕ) (F : ℝ → ℝ) (U : Finset ℕ) :=
  -harm v X (P \ U) (deriv F) (part v (Short.val U)) + eps*Short.mass X (P \ U)

theorem diagonal (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (hg : ∀ x, deriv F x ≤ 0)
    (hs : ∀ x, |deriv F x| ≤ 2) (hb : 660000*B ≤ v) (hu : U ⊆ P) :
    v^2*diagTerm v P F U ≤ ((2+eps)*Short.mass X P) *
       (1/(Short.val U:ℝ)*debit v X P F U) := by
  have hv' := zero_lt_one.trans_le hv
  let R := v*|raw v (P \ U) F (part v (Short.val U))|
  have hu' : Primes U := fun p e => hp _ (hu e)
  have h₀ : 0 < (Short.val U:ℝ) := by exact_mod_cast val_pos hu'
  obtain ⟨h₁,h₂⟩ := split hv hx (P:=P \ U) (fun p e => hp _ (mem_sdiff.mp e).1)
    he h hg hs hb (part_nn hv' (Short.val U))
  have h₃ : tot U*R ≤ ((2+eps)*Short.mass X P)*Short.val U := by
    apply (mul_le_mul_of_nonneg_left h₁ (tot_nn hu')).trans
    have hh := mul_le_mul_of_nonneg_left (remove_mass hp hu X)
      (show 0 ≤ 2+eps by norm_num [eps])
    linarith only [hh]
  have hr : 0 ≤ R := mul_nonneg hv'.le (abs_nonneg _)
  have h₄ := mul_le_mul h₃ h₂ hr ((mul_nonneg (tot_nn hu') hr).trans h₃)
  have h₅ := mul_le_mul_of_nonneg_right h₄ (sq_nonneg (1/(Short.val U:ℝ)))
  rw [diagTerm,mul_pow,← sq_abs (coeff U),coeff_abs]
  unfold debit
  unfold R at h₅
  convert h₅ using 1
  · rw [← sq_abs (raw _ _ _ _)]
    ring
  · field_simp;ring

#print axioms split
#print axioms diagonal
end EHReflect.Resolution.Sharp
