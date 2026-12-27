import EHReflect.ABudgetRate15Move

/-! Apply the restricted translation to the actual complementary divisor identity. -/
noncomputable section
namespace EHReflect.Resolution.ABudgetRate15

open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Four
open scoped ContDiff

open Moments SizedLimit Leibniz
open ABudgetRate15Base (curvature fraction part_pos part_paid reverse_low leadingRate scale shieldRate)

def power_bill (o : Mode) (k j : ℕ) (b D B L : ℝ) (g : Parts → ℝ) (X : ℕ) :=
  (Moments.cutoff b o.loss)^j * (2 *
    bill o X k (b+o.loss) b (2*Moments.cutoff b o.loss) D B L (g ∘ topUp))

variable {o : Mode} {b D B K : ℝ} {X k j : ℕ} {g : Parts → ℝ}

theorem cover (p : PowerDomain o b k D g)
    (hC : Guard X shieldRate) (hf : ReverseCost j B) (hj : j=2∨j=3)
    (hk : SmoothCost 7 K (reversePower j)) (hrough : 1+Real.log (pre X)≤(2*Moments.cutoff b o.loss)*Real.log X) (hlog : 32≤Real.log (pre X)) (hv : 132*K ≤ Real.log (pre X))
    (hr : AbsRoom o X k (b+o.loss) b (2*Moments.cutoff b o.loss) D (g ∘ topUp))
    (hg : Real.log 3 / Real.log X ≤ fraction B*(2*Moments.cutoff b o.loss)) :
    |o.charge X k (idealPower X j b g) -
      (powerTest j (Moments.cutoff b o.loss) b g).observed o X k {1}| ≤
      power_bill o k j b D B (curvature j) g X := by
  let h := Moments.cutoff b o.loss
  have hh : 0 < h := p.span
  obtain ⟨h₁,h₂⟩ := hf _ (mul_pos (by norm_num : (0:ℝ)<2) hh)
  have ht := partial_pay hr hC (reverse_smooth j) h₁ h₂ hk (reverse_low j hj) hrough hlog hv hg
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


#print axioms cover

end EHReflect.Resolution.ABudgetRate15
