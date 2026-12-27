import EHReflect.RankUpper

/-! At rank three a single ordering with a residual above one quarter
can dominate all six, since the product weight is permutation invariant. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit Moments

def tall (l : Parts) := if 1/4 < firstVal l then l.prod else 0
def thirdGate (x : Parts) : ℝ := if x.sum ≤ 3/4 then 1 else 0

variable {X Y T : ℕ} {x : Parts}

theorem tall_order (h : RealColumn X Y) (hx : Real.log 3 / Real.log X < 1/4)
    (hr : Y.primeFactors.card = 3) :
    ∃ l ∈ orders Y, 1/4 < firstVal (digits (Real.log X) l) := by
  have hp : ∃ p ∈ Y.primeFactors, 1/4 < part (Real.log X) p := by
    by_contra! hh
    have hl : ∀ x ∈ parts (Real.log X) Y, x ≤ 1/4 := by
      intro x ht
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
      exact hh p (mem_toList.mp hp)
    have hu := Limit.sum_max hl
    rw [parts_sum _ h.sq,prime_parts_length,hr] at hu
    norm_num at hu
    linarith only [(abs_le.mp h.near).1,hx,hu]
  obtain ⟨p,hp,hp'⟩ := hp
  have hh := toList_insert (show p ∉ Y.primeFactors.erase p by simp)
  rw [insert_erase hp] at hh
  refine ⟨_,orders_mem.mpr hh.symm,?_⟩
  simpa only [digits,List.map_cons,firstVal,List.getD_cons_zero,
    digit_eq h.log_pos (Nat.prime_of_mem_primeFactors hp)] using hp'

theorem tall_six (h : RealColumn X Y) (hx : Real.log 3 / Real.log X < 1/4) :
    ranked (Real.log X) 3 Y List.prod ≤ 6 * ranked (Real.log X) 3 Y tall := by
  by_cases hr : Y.primeFactors.card = 3
  · obtain ⟨l,hl,hp⟩ := tall_order h hx hr
    have he : (orders Y).filter (fun l => l.length = 3) = orders Y :=
      filter_eq_self.mpr (fun _ ht => (orders_length ht).trans hr)
    rw [ranked,ranked,he]
    have hh (t : List ℕ) (_ : t ∈ orders Y) :
        0 ≤ (digits (Real.log X) t).prod * tall (digits (Real.log X) t) := by
      unfold tall
      split
      · exact mul_self_nonneg _
      · rw [mul_zero]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (single_le_sum hh hl)
      (by norm_num : (0:ℝ) ≤ 6))
    rw [tall,if_pos hp,← show ((orders Y).card:ℝ) = 6 by rw [orders_card,hr]; norm_num [Nat.factorial],
      ← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro t ht
    rw [(digits_perm h.log_pos ht).prod_eq,(digits_perm h.log_pos hl).prod_eq]
  have he : (orders Y).filter (fun l => l.length = 3) = ∅ :=
    filter_eq_empty_iff.mpr fun _ h₁ h₂ => hr ((orders_length h₁).symm.trans h₂)
  simp only [ranked,he,sum_empty,mul_zero,le_refl]

theorem tall_le (ht : PrefixRoom X 2 x T) :
    (if T.Prime then part (Real.log X) T * tall (part (Real.log X) T::x) else 0) ≤
      thirdGate x * (shield (1/64)).actual (Real.log X) T := by
  have hn : 0 ≤ thirdGate x * (shield (1/64)).actual (Real.log X) T :=
    mul_nonneg (by unfold thirdGate; split <;> norm_num) (shield_nn _ _ _)
  split
  · rename_i hp
    rw [tall]
    split
    · rename_i hh
      change 1/4 < part (Real.log X) T at hh
      rw [thirdGate,if_pos (by linarith only [hh,ht.lower] : x.sum ≤ 3/4),shield,Lane.actual,
        sieve_prime_one (by norm_num) (by linarith only [hh]) hp,one_pow,one_mul]
      exact (mul_le_of_le_one_right ht.nonneg
        (Opened.inBox_prod (ht.box.cons ht.here))).trans ht.here.2
    · rw [mul_zero]; exact hn
  · exact hn

theorem tall_prefix (h : RealColumn X Y) (hx : Real.log 3 / Real.log X < 1/4) :
    ranked (Real.log X) 3 Y List.prod ≤ 6 *
      prefixSum (Real.log X) 2 Y (fun x T => thirdGate x * (shield (1/64)).actual (Real.log X) T) := by
  apply (tall_six h hx).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show 3 = 2+1 from rfl,ranked_prime h.sq h.log_pos,prefix_words h.sq,prefix_words h.sq]
  apply sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (tall_le (h.room hl)) (digits_prod _ _).le

#print axioms tall_six
#print axioms tall_le
end EHReflect.Arithmetic
