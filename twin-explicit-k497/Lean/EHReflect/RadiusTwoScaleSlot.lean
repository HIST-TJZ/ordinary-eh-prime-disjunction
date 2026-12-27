import EHReflect.RadiusSlotNorm
import EHReflect.RadiusSlotPoint

/-! Polynomial degree D and reciprocal cutoff R need not agree. The only
exceptional price is a zero lowered count, hence a unit original count. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff
open Moments Grid Geo Limit Occupied

variable {u : Word} {D R n : ℕ} {c : Parts → ℝ} {B : ℝ}

def extraSlot (R D i : ℕ) : ℝ := if i=0 then R*D else 0

theorem slot_norm_two (hd : 0 < D) (hl : u.length = n+1) (hg : grade u = D) (i : ℕ) :
    chip R (slot u i) * ((D.factorial:ℝ) * (∫ t, mon (eraseOne u i) t ∂simplex n 1)) ≤
      (2*(D:ℝ)^2) * (1/((slot u i:ℝ)+1)) + extraSlot R D (slot u i) := by
  by_cases hz : slot u i = 0
  · have he := erase_grade u i
    rw [if_pos hz,add_zero,hg] at he
    rw [mono_norm ((erase_len u i).trans hl) he hd,hz,chip,if_pos rfl,extraSlot,if_pos rfl]
    push_cast
    norm_num
  · have he : chip R (slot u i) = chip D (slot u i) := by simp [chip,hz]
    rw [he,extraSlot,if_neg hz,add_zero]
    exact slot_norm hd hl hg i

theorem slot_compare_two (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hd : 0 < D) (hl : u.length = n+1) (hg : grade u = D) (hB : 0 ≤ B) (i : ℕ) :
    (D.factorial:ℝ) * (∫ t, chip R (slot u i) * mon (eraseOne u i) t *
      chance (n+1) D t * c t ∂simplex n 1) ≤ B*((2*(D:ℝ)^2) * (1/((slot u i:ℝ)+1)) + extraSlot R D (slot u i)) := by
  have he : grade (eraseOne u i) ≤ D := by have := erase_grade u i;omega
  have hh := lower_chance hc hm ((erase_len u i).trans hl) he hB
  have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh
    (chip_nn R (slot u i))) (Nat.cast_nonneg D.factorial)
  simp_rw [mul_assoc (chip R (slot u i)),integral_const_mul]
  refine h₁.trans ?_
  rw [show (D.factorial:ℝ)*(chip R (slot u i)*(B*(∫ t, mon (eraseOne u i) t ∂simplex n 1))) = B*(chip R (slot u i)*((D.factorial:ℝ)*(∫ t, mon (eraseOne u i) t ∂simplex n 1))) by ring]
  exact mul_le_mul_of_nonneg_left (slot_norm_two (R:=R) hd hl hg i) hB

theorem extra_slots (R D : ℕ) (u : Word) :
    (∑ i ∈ range u.length, extraSlot R D (slot u i)) = (R:ℝ)*D*(u.count 0) := by
  induction u with
  | nil => simp
  | cons a u ih =>
    rw [List.length_cons,sum_range_succ']
    simp only [slot,ih,List.count_cons,beq_iff_eq]
    by_cases h : a=0
    · subst a
      simp [extraSlot]
      push_cast
      ring
    · simp [extraSlot,h]

#print axioms slot_norm_two
#print axioms slot_compare_two
#print axioms extra_slots
end EHReflect.Resolution.Radius
