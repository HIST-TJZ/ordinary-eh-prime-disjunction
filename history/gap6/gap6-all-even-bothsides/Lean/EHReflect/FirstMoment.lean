import EHReflect.CubeDiff
import EHReflect.TruncatedMass
import EHReflect.BumpStripe

/-! First moment of a bump localized away from zero and one. No
fractional derivative is needed. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Finset

theorem absQ_elim (F : ℝ → ℝ) (l : Parts) :
    absQ F (finish 1 l) ≤ absQ F l + absQ (reverseProfile F) l := by
  unfold absQ finish
  rw [Q_perm (List.perm_append_singleton _ _) F,
    Q_eliminate _ _ _ 1 (by ring)]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  exact le_rfl

theorem absQ_symm (F : ℝ → ℝ) : SymmetricTest (absQ F) :=
  fun _ _ he => congrArg abs (Q_perm he F)

theorem absQ_cells {F : ℝ → ℝ} {u : ℝ} (hu : 0 < u) (hF : ProfileTest F)
    (hr : ProfileTest (reverseProfile F)) (n : ℕ) :
    natInt n u 1 (absQ F) ≤
      (cubeAbs n u F + cubeAbs n u (reverseProfile F)) / n.factorial := by
  have ht := hF.absQ_test (n+1)
  have hi := natInt_cube hu zero_le_one le_rfl ht (absQ_symm F)
  rw [one_mul] at hi
  rw [hi]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h₁ := ((density_test hu _).mul (hF.absQ_test n)).cube_integrable
  have h₂ := ((density_test hu _).mul (hr.absQ_test n)).cube_integrable
  unfold cubeAbs
  rw [← integral_add h₁ h₂]
  apply integral_mono (cubeCell_integrable hu le_rfl ht) (h₁.add h₂)
  intro l
  simp only [Pi.add_apply,cubeCell,sieveGate,← mul_add]
  split
  · exact mul_le_mul_of_nonneg_left (absQ_elim _ _) (density_nonneg hu _)
  · exact mul_nonneg (density_nonneg hu _) (add_nonneg (abs_nonneg _) (abs_nonneg _))

variable {η M : ℝ} {F g : ℝ → ℝ}

theorem CenterBump.zeros (h : CenterBump η M F g) :
    F 0 = 0 ∧ reverseProfile F 0 = 0 := by
  exact ⟨h.out _ (Or.inl (by linarith [h.narrow])),h.out (1-0) (Or.inr (by norm_num))⟩

theorem CenterBump.first_rank (h : CenterBump η M F g) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (n : ℕ) : natInt (n+1) u 1 (absQ F) ≤
      16*M*η^2 * (2*Real.log (1/u))^n / n.factorial := by
  have h₁ := h.stripe.cube_first hu hu' n
  have h₂ := h.reverse_stripe.cube_first hu hu' n
  rw [times_over h.zeros.1] at h₁
  rw [times_over h.zeros.2] at h₂
  have hr := h.reverse_stripe.scaled
  rw [times_over h.zeros.2] at hr
  refine (absQ_cells hu h.profile hr (n+1)).trans ?_
  apply (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by positivity :
    0 ≤ ((n+1).factorial:ℝ))).trans
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  apply le_of_eq
  field_simp
  ring

theorem CenterBump.first_total (h : CenterBump η M F g) {u a : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (ha : 0 ≤ a) (m : ℕ) :
    rankTotal m u 1 (rankTilt a) (absQ F) ≤ 16*M*η^2*a^2 * Real.exp (2*a*Real.log (1/u)) := by
  have hm := h.nonneg
  have hp := h.width
  have hz : F 1 = 0 := by simpa [reverseProfile] using h.zeros.2
  have ht : natInt 0 u 1 (absQ F) = 0 := by
    rw [natInt,simplex_atom zero_lt_one,integral_dirac,absQ,Q_single,h.zeros.1,hz]
    simp
  cases m with
  | zero => simp only [rankTotal,range_zero,sum_empty]; positivity
  | succ m =>
    rw [rankTotal,sum_range_succ',ht,mul_zero,add_zero]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
      (mul_nonneg (by positivity : 0 ≤ 2*a) (log_inv_nn hu hu')) m) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    refine (mul_le_mul_of_nonneg_left (h.first_rank hu hu' n)
      (pow_nonneg ha (n+1+1))).trans ?_
    rw [pow_succ a (n+1),pow_succ a n, mul_pow, mul_pow, mul_pow]
    exact le_of_eq (by ring)

#print axioms CenterBump.first_total
end EHReflect
