import EHReflect.PowerMoment

/-! Exact payment for the complementary polynomial on the real
finite board, uniformly in the movement of the residual endpoint. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments

def ReverseCost (j : ℕ) (B : ℝ) :=
  ∀ s : ℝ, 0 < s → ShortProfile B s s (reversePower j) ∧
    ∀ t : ℝ, 0 ≤ t → ShortProfile B s s (slide (deriv (reversePower j)) t)

def errorPower (o : Mode) (k j : ℕ) (b D B C : ℝ) (g : Parts → ℝ) (X : ℕ) :=
  (cutoff b o.loss)^j * (4 *
    envelopeCost o X k (b+o.loss) b (2*cutoff b o.loss) D B C (g ∘ topUp))

variable {o : Mode} {b D B C : ℝ} {X k j : ℕ} {g : Parts → ℝ}

theorem PowerDomain.completion (p : PowerDomain o b k D g)
    (hC : ShieldBound C) (hf : ReverseCost j B)
    (hr : AbsRoom o X k (b+o.loss) b (2*cutoff b o.loss) D (g ∘ topUp))
    (hg : Real.log 3 / Real.log X ≤ cutoff b o.loss) :
    |o.charge X k (idealPower X j b g) -
      (powerTest j (cutoff b o.loss) b g).observed o X k {1}| ≤
      errorPower o k j b D B C g X := by
  let h := cutoff b o.loss
  have hh : 0 < h := p.span
  obtain ⟨h₁,h₂⟩ := hf _ (mul_pos (by norm_num : (0:ℝ)<2) hh)
  have ht := hr.moving hC (reverse_smooth j) h₁ h₂ (by linarith only [hg,p.span])
  rw [powerTest,Test.plain_charge]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg hh.le j))
  rw [← Mode.charge_mul]
  apply p.mode.charge_error
  intro x T Z _ hT _
  change |g (topUp x) * (sieve (Real.log X) (complete j (1-x.sum)) T * shieldAt X b Z) -
      g (topUp x) * (sieve (Real.log X) (shortPower j (1-x.sum) h) T * shieldAt X b Z)| ≤ _
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_nonneg (p.nn _),
    abs_of_nonneg (show 0 ≤ shieldAt X b Z from shield_nn _ _ _),
    shifted_abs X j hT.sq _ hh]
  simp only [movedPay,absolutePay,Function.comp_apply,h]
  exact le_of_eq (by ring)

#print axioms PowerDomain.completion
end EHReflect.Arithmetic
