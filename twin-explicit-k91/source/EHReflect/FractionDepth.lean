import EHReflect.FractionCompare
import EHReflect.FractionRanks

/-! Track the total simplex length in the rank-one error, so no inverse small daughter length remains. -/
noncomputable section
namespace EHReflect.Fractional
open Filter Topology MeasureTheory Finset Set Moments

variable {s M ε : ℝ} {p g : ℝ → ℝ}

theorem abs_segment {f : ℝ → ℝ} (hs : 0 ≤ s) (hv : ∀ x ∈ Icc 0 s, |f x| ≤ M) :
    |∫ x in (0:ℝ)..s, f x| ≤ M*s := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const (a:=0) (b:=s) (C:=M) (f:=f)
    (fun x hx => by rw [Real.norm_eq_abs];rw [uIoc_of_le hs] at hx;exact hv x ⟨hx.1.le,hx.2⟩)
  rwa [Real.norm_eq_abs,sub_zero,abs_of_nonneg hs] at he

theorem Close.baseCost (h : Close s M ε p g) (hs : 0 ≤ s) (hu : s ≤ 1)
    (hp : Continuous p) (hg : Continuous g) :
    (∫ x in (0:ℝ)..s, g x)^2 ≤ (∫ x in (0:ℝ)..s, p x)^2 + s*loss M ε := by
  have hd : |(∫ x in (0:ℝ)..s, p x)-(∫ x in (0:ℝ)..s, g x)| ≤ ε*s := by
    rw [← intervalIntegral.integral_sub (hp.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    exact abs_segment hs h.diff
  have hi := abs_segment hs h.size
  have hv := product_error (mul_nonneg h.cap hs) (mul_nonneg h.eps hs) hd hd hi hi
  have he : loss (M*s) (ε*s) ≤ s*loss M ε := by
    rw [show loss (M*s) (ε*s) = s*s*loss M ε by unfold loss;ring]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hs hu) (lossNN h.cap h.eps)
  linarith only [(abs_le.mp hv).1,he]

theorem growth (hM : 0 ≤ M) (he : 0 ≤ ε) (m : ℕ) :
    tilt * (loss M ε + 5^m * loss (2*M) (2*ε)) ≤ 5^(m+1) * loss M ε := by
  have h₀ : 1 ≤ (5:ℝ)^m := one_le_pow₀ (by norm_num)
  have h₁ : loss (2*M) (2*ε) = 4*loss M ε := by unfold loss;ring
  rw [h₁,tilt,pow_succ]
  linarith only [lossNN hM he,mul_le_mul_of_nonneg_right h₀ (lossNN hM he)]

theorem tilted_add {a b c d : ℝ} (hs : 0 ≤ s) (hM : 0 ≤ M) (he : 0 ≤ ε)
    {m : ℕ} (h₁ : a ≤ b + s*loss M ε)
    (h₂ : c ≤ d + s*(5^m*loss (2*M) (2*ε))) :
    tilt*(a+c) ≤ tilt*(b+d) + s*(5^(m+1)*loss M ε) := by
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) tilt_pos.le,
    mul_le_mul_of_nonneg_left (growth hM he m) hs]

#print axioms abs_segment
#print axioms Close.baseCost
#print axioms growth
#print axioms tilted_add
end EHReflect.Fractional
