import EHReflect.RadiusSlotPoint
import EHReflect.RadiusSlotNorm

/-! The integrated price of the reciprocal minimum is charged to reciprocal counts, including unit counts. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {u : Word} {D n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem radial_compare (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hd : 0 < D) (hl : u.length = n+1) (hg : grade u = D) (hB : 0 ≤ B) :
    (D.factorial:ℝ) * (∫ t, mon u t * radius D t * chance (n+1) D t * c t ∂simplex n 1) ≤
      (B*(2*(D:ℝ)^2)) * reciprocal (higher u) := by
  have hu : STest (n+1) (mon u) := by rw [← hl];exact mon_test _
  have h₁ := (((hu.mul (continuous_STest (rad_cont hd) _)).mul
    (chance_test (n+1) D)).mul (hc _)).integrable (n:=n) (s:=1) le_rfl
  have h₂ (i : ℕ) (_ : i ∈ range u.length) :
      Integrable (fun t => chip D (slot u i) * mon (eraseOne u i) t *
        chance (n+1) D t * c t) (simplex n 1) := by
    have h : STest (n+1) (mon (eraseOne u i)) := by
      rw [← hl,← erase_len u i];exact mon_test _
    exact ((((STest.const _ _).mul h).mul (chance_test _ _)).mul (hc _)).integrable le_rfl
  have h₃ : (∫ t, mon u t * radius D t * chance (n+1) D t * c t ∂simplex n 1) ≤
      ∫ t, ∑ i ∈ range u.length, chip D (slot u i) * mon (eraseOne u i) t *
        chance (n+1) D t * c t ∂simplex n 1 := by
    apply integral_mono_ae h₁ (integrable_finset_sum _ h₂)
    filter_upwards [hp n,simplex_box n (s:=1) le_rfl] with t ht hb
    rw [← sum_mul,← sum_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (slot_point hd hb.2 (by rw [hb.1];omega) u (hb.1.trans hl.symm))
      (chance_nn hb.2 (n+1) D)) ht
  rw [integral_finset_sum _ h₂] at h₃
  refine (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans ?_
  rw [← slots,mul_sum,mul_sum]
  exact sum_le_sum fun i _ => slot_compare hc hm hd hl hg hB i

#print axioms radial_compare

end EHReflect.Resolution.Radius
