import EHReflect.RadiusSlot
import EHReflect.RadiusCompare

/-! The one-unit decrease in the integral degree costs at most D. This cancels with the reciprocal coordinate. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {u : Word} {D n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem slot_norm (hd : 0 < D) (hl : u.length = n+1) (hg : grade u = D) (i : ℕ) :
    chip D (slot u i) * ((D.factorial:ℝ) * (∫ t, mon (eraseOne u i) t ∂simplex n 1)) ≤
      (2*(D:ℝ)^2) * (1/((slot u i:ℝ)+1)) := by
  have he := erase_grade u i
  have hx := (erase_len u i).trans hl
  by_cases hz : slot u i = 0
  · rw [if_pos hz,add_zero,hg] at he
    rw [mono_norm hx he hd,hz,chip,if_pos rfl]
    norm_num
    nlinarith
  rw [if_neg hz,hg] at he
  have hp : 0 < grade (eraseOne u i) := by
    unfold grade
    omega
  have hu : (D.factorial:ℝ) * (∫ t, mon (eraseOne u i) t ∂simplex n 1) ≤ (D:ℝ)^2 := by
    have hw : D.factorial = D * (grade (eraseOne u i)).factorial := by
      rw [← he,Nat.factorial_succ]
    rw [hw,Nat.cast_mul,mul_assoc,mono_norm hx rfl hp,pow_two]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_left hu (chip_nn _ _)).trans ?_
  have hv : 1/(slot u i:ℝ) ≤ 2/((slot u i:ℝ)+1) := by
    have hi : (1:ℝ) ≤ slot u i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
    have hi' : (0:ℝ) < slot u i := by linarith
    rw [div_le_div_iff₀ hi' (by positivity)]
    linarith
  rw [chip,if_neg hz]
  exact (mul_le_mul_of_nonneg_right hv (sq_nonneg (D:ℝ))).trans_eq (by ring)

theorem slot_compare (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hd : 0 < D) (hl : u.length = n+1) (hg : grade u = D) (hB : 0 ≤ B) (i : ℕ) :
    (D.factorial:ℝ) * (∫ t, chip D (slot u i) * mon (eraseOne u i) t *
      chance (n+1) D t * c t ∂simplex n 1) ≤ (B*(2*(D:ℝ)^2)) * (1/((slot u i:ℝ)+1)) := by
  have he : grade (eraseOne u i) ≤ D := by have := erase_grade u i;omega
  have hh := lower_chance hc hm ((erase_len u i).trans hl) he hB
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (chip_nn D (slot u i))) (Nat.cast_nonneg D.factorial)
  simp_rw [mul_assoc (chip D (slot u i)),integral_const_mul]
  refine le_trans h₁ ?_
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (slot_norm hd hl hg i) hB).trans_eq ?_)
  · ring
  · ring

#print axioms slot_norm
#print axioms slot_compare

end EHReflect.Resolution.Radius
