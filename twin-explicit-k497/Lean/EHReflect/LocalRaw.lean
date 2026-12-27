import EHReflect.LocalSector

/-! Keep absolute slopes in the second factor of each tagged diagonal. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X : ℕ} {v B x M : ℝ} {U P : Finset ℕ} {F : ℝ → ℝ}

theorem split (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (_hd : 0 ≤ M)
    (hs : ∀ x, 0 ≤ x → |deriv F x| ≤ M) (hb : 66*B ≤ v) (ht : 0 ≤ x) :
    v*|raw v P F x| ≤ (M+1)*Short.mass X P ∧
    v*|raw v P F x| ≤ -harm v X P (fun t => -|deriv F t|) x + Short.mass X P := by
  have hv' := zero_lt_one.trans_le hv
  have h₁ := raw_main (k:=0) hv hx hp he h ht
  have h₂ : |v*raw v P F x + harm v X P (deriv F) x| ≤ Short.mass X P := by
    apply le_of_mul_le_mul_left _ hv'
    exact h₁.trans (mul_le_mul_of_nonneg_right hb (mass_nn X P))
  have h₃ := abs_sub (v*raw v P F x + harm v X P (deriv F) x) (harm v X P (deriv F) x)
  have h₄ := harm_le hv' ht hs X P
  rw [add_sub_cancel_right,abs_mul,abs_of_pos hv'] at h₃
  refine ⟨by linarith only [h₂,h₃,h₄],?_⟩
  have ha : |harm v X P (deriv F) x| ≤ -harm v X P (fun t => -|deriv F t|) x := by
    rw [harm,harm,← sum_neg_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro n _
    rw [abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n),neg_div,neg_neg]
  linarith only [h₂,h₃,ha]

def debit (v : ℝ) (X : ℕ) (P : Finset ℕ) (F : ℝ → ℝ) (U : Finset ℕ) :=
  -harm v X (P \ U) (fun t => -|deriv F t|) (part v (Short.val U)) + Short.mass X (P \ U)

theorem diagonal (hv : 1 ≤ v) (hx : v ≤ Real.log X) (hp : Primes P)
    (he : Ends F) (h : SmoothCost 6 B F) (hd : 0 ≤ M)
    (hs : ∀ x, 0 ≤ x → |deriv F x| ≤ M) (hb : 66*B ≤ v) (hu : U ⊆ P) :
    v^2*diagTerm v P F U ≤ ((M+1)*Short.mass X P) *
       (1/(Short.val U:ℝ)*debit v X P F U) := by
  have hv' := zero_lt_one.trans_le hv
  let R := v*|raw v (P \ U) F (part v (Short.val U))|
  have hu' : Primes U := fun p e => hp _ (hu e)
  have h₀ : 0 < (Short.val U:ℝ) := by exact_mod_cast val_pos hu'
  obtain ⟨h₁,h₂⟩ := split hv hx (P:=P \ U) (fun p e => hp _ (mem_sdiff.mp e).1)
    he h hd hs hb (part_nn hv' (Short.val U))
  have h₃ : tot U*R ≤ ((M+1)*Short.mass X P)*Short.val U := by
    apply (mul_le_mul_of_nonneg_left h₁ (tot_nn hu')).trans
    have hh := mul_le_mul_of_nonneg_left (Sharp.remove_mass hp hu X)
      (show 0 ≤ M+1 by positivity)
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

end EHReflect.Resolution.Localize
