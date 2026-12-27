import EHReflect.TopProbe

/-! Simple boundedness and support checks for a lane. A squared
profile pays twice its width, even if the two slot subsets overlap. -/
noncomputable section
namespace EHReflect.Arithmetic.Lane
open Short Finset Pack Opened

structure Controls (R : Lane) (B b : ℝ) : Prop where
  nn : 0 ≤ B
  bound : ∀ L, 0 < L → ∀ z : Slots, |R.term L z| ≤ B
  support : ∀ L, 0 < L → ∀ z : Slots, Primes (total z) → R.term L z ≠ 0 →
    part L (Short.val (total z)) ≤ b

variable {L B b : ℝ} {F : ℝ → ℝ} {S T : Finset ℕ}

theorem piece_abs (F : ℝ → ℝ) (L : ℝ) (S : Finset ℕ) :
    |piece F L S| = |F (part L (Short.val S))| := by simp [piece,abs_mul,abs_pow]

theorem piece_support (he : ∀ x, b < x → F x = 0) (hs : piece F L S ≠ 0) :
    part L (Short.val S) ≤ b :=
  le_of_not_gt fun e => hs (by rw [piece,he _ e,mul_zero])

theorem linear_ctrl (hf : ∀ x, 0 ≤ x → |F x| ≤ B) (he : ∀ x, b < x → F x = 0) :
    (linear F).Controls B b where
  nn := (abs_nonneg _).trans (hf 0 le_rfl)
  bound L hl z := by
    rw [term]
    split
    · rw [piece_abs]; exact hf _ (part_nn hl _)
    · rw [abs_zero]; exact (abs_nonneg _).trans (hf 0 le_rfl)
  support L _ z _ hs := by
    rw [term] at hs
    split at hs
    · rename_i h
      rw [total,h,union_empty]
      exact piece_support he hs
    · exact (hs rfl).elim

theorem part_union (hl : 0 < L) (hp : Primes (S ∪ T)) :
    part L (Short.val (S ∪ T)) ≤ part L (Short.val S) + part L (Short.val T) := by
  have hs := primes_mono hp subset_union_left
  have ht := primes_mono hp subset_union_right
  rw [Short.val,Short.val,Short.val,part_product _ _ hp,part_product _ _ hs,part_product _ _ ht,
    ← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => part_nn hl _)

theorem square_ctrl (hf : ∀ x, 0 ≤ x → |F x| ≤ B) (he : ∀ x, b < x → F x = 0) :
    (squared F).Controls (B^2) (2*b) where
  nn := sq_nonneg _
  bound L hl z := by
    rw [term,abs_mul,piece_abs,piece_abs,sq]
    exact mul_le_mul (hf _ (part_nn hl _)) (hf _ (part_nn hl _)) (abs_nonneg _)
      ((abs_nonneg _).trans (hf 0 le_rfl))
  support L hl z hp hs := by
    rw [term] at hs
    refine (part_union hl hp).trans ?_
    rw [two_mul]
    exact add_le_add (piece_support he (left_ne_zero_of_mul hs))
      (piece_support he (right_ne_zero_of_mul hs))

#print axioms linear_ctrl
#print axioms square_ctrl
end EHReflect.Arithmetic.Lane
