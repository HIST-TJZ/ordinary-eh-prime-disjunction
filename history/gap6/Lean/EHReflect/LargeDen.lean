import EHReflect.BlockFee

/-! Replacing 1/phi(q) by 1/q with a relative error uniform in every
permitted squarefree large modulus. -/
noncomputable section
namespace EHReflect.Short
open Finset

variable {X w : ℕ} {S : Finset ℕ}

theorem Window.large_card (hw : Window X w) (hs : S ⊆ large X w)
    (hx : val S ≤ X) : (S.card:ℝ) ≤ Real.log X := by
  have hh := primes_mono (prime_large _ _) hs
  calc
    _ = ∑ _ ∈ S, (1:ℝ) := by simp
    _ ≤ ∑ p ∈ S, Real.log p := sum_le_sum fun p hp => hw.lower.trans
      (Real.log_le_log hw.pos (by exact_mod_cast (large_mem.mp (hs hp)).2.2.le))
    _ = _ := sum_log_val hh
    _ ≤ _ := Real.log_le_log (by exact_mod_cast val_pos hh) (by exact_mod_cast hx)

theorem large_gap (hs : S ⊆ large X w) :
    ((val S:ℝ) - tot S)*w ≤ S.card * (val S:ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp [val,tot]
  | @insert p S hp ih =>
    obtain ⟨ha,hb⟩ := insert_subset_iff.mp hs
    have hl : (w:ℝ) ≤ p := by exact_mod_cast (large_mem.mp ha).2.2.le
    have hh := primes_mono (prime_large _ _) hb
    have he := mul_le_mul (tot_le hh) hl (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have hv : val (insert p S) = p * val S := prod_insert hp
    have ht : tot (insert p S) = ((p:ℝ)-1) * tot S := prod_insert hp
    rw [hv,ht,card_insert_of_not_mem hp,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
    linarith only [he,mul_le_mul_of_nonneg_left (ih hb) (Nat.cast_nonneg (α:=ℝ) p)]

theorem Window.large_den (hw : Window X w) (hs : S ⊆ large X w) (hx : val S ≤ X) :
    |1/tot S - 1/(val S:ℝ)| ≤ Real.log X * (1/w) * (1/tot S) := by
  have hh := primes_mono (prime_large _ _) hs
  have h₁ := tot_pos hh
  have h₂ : (0:ℝ) < val S := by exact_mod_cast val_pos hh
  have h₃ := hw.pos
  have he := (large_gap hs).trans (mul_le_mul_of_nonneg_right (hw.large_card hs hx) h₂.le)
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le h₁ (tot_le hh)))]
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right he h₁.le]

#print axioms Window.large_den
end EHReflect.Short
