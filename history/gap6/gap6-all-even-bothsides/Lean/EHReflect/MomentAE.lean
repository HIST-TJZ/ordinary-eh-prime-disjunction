import EHReflect.DensityCompare

/-! Pointwise a.e. estimates from localized weighted integral estimates.
The inner support boundary and the region of application are separated. -/
noncomputable section
namespace EHReflect.Limit
open Filter MeasureTheory Set Moments

variable {n : ℕ} {f g y : Parts → ℝ} {D : ℝ}

theorem signed_local (hf : STest (n+1) f) (hg : STest (n+1) g)
    (hy : Continuous y) (D : ℝ)
    (h : ∀ k : Parts → ℝ, Continuous k → (∀ t, 0 ≤ k t) →
      (∀ t, y t ≤ D → k t = 0) →
      (∫ t, f t*k t ∂simplex n 1) ≤ ∫ t, g t*k t ∂simplex n 1) :
    ∀ᵐ t ∂simplex n 1, D < y t → f t ≤ g t := by
  let w := fun t => max 0 (y t - D)
  have hc : Continuous w := continuous_const.max (hy.sub continuous_const)
  have he : (fun t => f t*w t) ≤ᵐ[simplex n 1] (fun t => g t*w t) := by
    apply signed_le (hf.mul (continuous_STest hc _)) (hg.mul (continuous_STest hc _))
    intro k hk hp
    simp only [mul_assoc]
    apply h _ (hc.mul hk) (fun t => mul_nonneg (le_max_left _ _) (hp t))
    intro t ht
    rw [show w t = 0 from max_eq_left (sub_nonpos.mpr ht),zero_mul]
  filter_upwards [he] with t ht
  intro hl
  exact le_of_mul_le_mul_right ht (lt_of_lt_of_le (sub_pos.mpr hl) (le_max_right _ _))

theorem abs_local (hf : STest (n+1) f) (hy : Continuous y) (D B : ℝ)
    (h : ∀ k : Parts → ℝ, Continuous k → (∀ t, 0 ≤ k t) →
      (∀ t, y t ≤ D → k t = 0) →
      |∫ t, f t*k t ∂simplex n 1| ≤ B * (∫ t, k t ∂simplex n 1)) :
    ∀ᵐ t ∂simplex n 1, D < y t → |f t| ≤ B := by
  have hu : ∀ᵐ t ∂simplex n 1, D < y t → f t ≤ B := by
    apply signed_local hf (STest.const _ B) hy D
    intro k hk hp hz
    rw [integral_const_mul]
    exact (abs_le.mp (h k hk hp hz)).2
  have hl : ∀ᵐ t ∂simplex n 1, D < y t → -B ≤ f t := by
    apply signed_local (STest.const _ (-B)) hf hy D
    intro k hk hp hz
    rw [integral_const_mul,neg_mul]
    exact (abs_le.mp (h k hk hp hz)).1
  filter_upwards [hu,hl] with t h₁ h₂
  exact fun ht => abs_le.mpr ⟨h₂ ht,h₁ ht⟩

theorem quad_test (hd : AllTests f) (M : ℝ) (n : ℕ) : STest (n+1) (quad M f) :=
  (((STest.coord _ 0).mul (hd _)).add ((hd _).branch_test (Nat.succ_pos n))).sub
    (((STest.const _ 2).mul (STest.coord _ 0)).mul (STest.const _ M))

theorem cubic_test (hd : AllTests f) (M : ℝ) (n : ℕ) : STest (n+1) (cubic M f) := by
  have hv : STest (n+1) firstVal := STest.coord _ _
  have hb := (hd _).branch_test (Nat.succ_pos n)
  have hbb := ((hd _).branch_test (Nat.succ_pos (n+1))).branch_test (Nat.succ_pos n)
  exact ((((hv.pow 2).mul (hd _)).add (((STest.const _ (3/2)).mul hv).mul hb)).add hbb).sub
    (((STest.const _ 3).mul (hv.pow 2)).mul (STest.const _ M))

#print axioms abs_local
#print axioms cubic_test
end EHReflect.Limit
