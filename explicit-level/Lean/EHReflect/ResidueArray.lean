import EHReflect.WeightedEH

/-! Finite families of congruences under ordinary EH. The choices of residues,
multiplicities and signs may change with X. There is no joint distribution assumption. -/
noncomputable section
namespace EHReflect
open Finset Filter

variable {ι : Type*}

def APdiff (X q a : ℕ) : ℝ := thetaAP X q a - (X:ℝ) / (q.totient:ℝ)

def arrayError (X : ℕ) (I : Finset ι) (q a : ι → ℕ) (w : ι → ℝ) :=
  ∑ i ∈ I, w i * APdiff X (q i) (a i)

theorem array_estimate {X k j : ℕ} {I : Finset ι} {q a : ι → ℕ} {w : ι → ℝ} {M : ℝ}
    (hlevel : ∀ i ∈ I, q i ∈ moduli X k)
    (hred : ∀ i ∈ I, a i < q i ∧ Nat.Coprime (a i) (q i))
    (hweight : ∀ l ∈ moduli X k,
      ∑ i ∈ I.filter (fun i => q i = l), |w i| ≤ M*(tau l)^j) :
    |arrayError X I q a w| ≤ M * weightedError X k j := by
  unfold arrayError weightedError
  rw [← sum_fiberwise_of_maps_to hlevel, mul_sum]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro l hl
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  have h := mul_le_mul_of_nonneg_right (hweight l hl) (maxErr_nonneg X l)
  rw [sum_mul, mul_assoc] at h
  apply le_trans _ h
  apply sum_le_sum
  intro i hi
  obtain ⟨hi',hi''⟩ := mem_filter.mp hi
  have harr := hred i hi'
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [← hi'']
  exact le_maxErr harr.1 harr.2

/-- Uniformity is inside the eventual quantifier. In particular each CRT residue may depend on
the current reflected centre and the individual row of the divisor expansion. -/
theorem EHAt.uniform_arrays {k : ℕ} (eh : EHAt k) (j D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop, ∀ (I : Finset ι)
      (q a : ι → ℕ) (w : ι → ℝ) (M : ℝ), 0 ≤ M →
      (∀ i ∈ I, q i ∈ moduli X k) →
      (∀ i ∈ I, a i < q i ∧ Nat.Coprime (a i) (q i)) →
      (∀ l ∈ moduli X k, ∑ i ∈ I.filter (fun i => q i = l), |w i| ≤ M*(tau l)^j) →
      |arrayError X I q a w| * (Real.log X)^D ≤ M*(B*X) := by
  obtain ⟨B,hB,he⟩ := eh.divisor_weighted j D
  refine ⟨B,hB,?_⟩
  filter_upwards [he] with X hX
  intro I q a w M hM hlevel hred hw
  have h := mul_le_mul_of_nonneg_right (array_estimate hlevel hred hw)
    (pow_nonneg (Real.log_natCast_nonneg X) D)
  rw [mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left hX hM)

theorem array_count_weight {I : Finset ι} {q : ι → ℕ} {w : ι → ℝ}
    {M : ℝ} {k X j : ℕ} (hM : 0 ≤ M)
    (hw : ∀ i ∈ I, |w i| ≤ M)
    (hcount : ∀ l ∈ moduli X k, ((I.filter (fun i => q i = l)).card:ℝ) ≤ (tau l)^j) :
    ∀ l ∈ moduli X k, ∑ i ∈ I.filter (fun i => q i = l), |w i| ≤ M*(tau l)^j := by
  intro l hl
  apply le_trans _ (mul_le_mul_of_nonneg_left (hcount l hl) hM)
  rw [mul_comm, ← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum (fun i hi => hw i (mem_filter.mp hi).1)

theorem modulus_one_member {X k : ℕ} (hX : 1 ≤ X) :
    1 ∈ moduli X k := by
  rw [moduli, mem_filter]
  exact ⟨mem_Icc.mpr ⟨le_rfl,hX⟩,by rw [one_pow]; exact one_le_pow₀ hX⟩

def theta (X : ℕ) : ℝ :=
  ∑ p ∈ range (X+1), if p.Prime then Real.log p else 0

theorem APdiff_one (X : ℕ) : APdiff X 1 0 = theta X - X := by
  simp only [APdiff,thetaAP, Nat.mod_one, and_true, Nat.totient_one, Nat.cast_one,
    div_one, theta]

theorem EHAt.chebyshev {k : ℕ} (eh : EHAt k) (D : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ X : ℕ in atTop,
      |theta X - X| * (Real.log X)^D ≤ B*X := by
  obtain ⟨B,hB,h⟩ := eh D
  refine ⟨B,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop 1] with X hX hpos
  apply le_trans _ hX
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.log_natCast_nonneg X) D)
  rw [← APdiff_one]
  exact (le_maxErr (X:=X) (by decide : 0 < 1) (by decide)).trans
    (single_le_sum (fun q _ => maxErr_nonneg X q) (modulus_one_member hpos))

#print axioms EHAt.uniform_arrays
#print axioms EHAt.chebyshev
end EHReflect
