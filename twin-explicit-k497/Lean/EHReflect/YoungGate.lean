import EHReflect.OppConclusion

/-! Expose two prime factors on the first column. Keep just one product, as required by the density integral. -/
noncomputable section
namespace EHReflect.Resolution.Quadratic
open Filter Topology MeasureTheory Limit Arithmetic Finset Set Tower Tilt
open scoped ContDiff

open Path Short Moments Opposite 

def gate (l : Parts) : ℝ := if 1/4 < firstVal l then 1 else 0

variable {X Y T : ℕ} {x : Parts}

theorem all_six (h : RealColumn X Y) (hx : Real.log 3 / Real.log X < 1/4) :
    ranked (Real.log X) 3 Y (fun _ => 1) ≤ 6 * ranked (Real.log X) 3 Y gate := by
  by_cases hr : Y.primeFactors.card = 3
  · obtain ⟨l,hl,hp⟩ := tall_order h hx hr
    have he : (orders Y).filter (fun l => l.length = 3) = orders Y :=
      filter_eq_self.mpr (fun _ ht => (orders_length ht).trans hr)
    rw [ranked,ranked,he]
    have hh (t : List ℕ) (_ : t ∈ orders Y) :
        0 ≤ (digits (Real.log X) t).prod * gate (digits (Real.log X) t) := by
      unfold gate
      split
      · exact mul_nonneg (digits_prod _ _).le zero_le_one
      · rw [mul_zero]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (single_le_sum hh hl)
      (by norm_num : (0:ℝ) ≤ 6))
    rw [gate,if_pos hp,← show ((orders Y).card:ℝ) = 6 by rw [orders_card,hr]; norm_num [Nat.factorial],
      ← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro t ht
    rw [(digits_perm h.log_pos ht).prod_eq,(digits_perm h.log_pos hl).prod_eq]
  have he : (orders Y).filter (fun l => l.length = 3) = ∅ :=
    filter_eq_empty_iff.mpr fun _ h₁ h₂ => hr ((orders_length h₁).symm.trans h₂)
  simp only [ranked,he,sum_empty,mul_zero,le_refl]

theorem large_le (ht : PrefixRoom X 2 x T) :
    (if T.Prime then part (Real.log X) T * gate (part (Real.log X) T::x) else 0) ≤
      thirdGate x * (shield (1/64)).actual (Real.log X) T := by
  have hn : 0 ≤ thirdGate x * (shield (1/64)).actual (Real.log X) T :=
    mul_nonneg (by unfold thirdGate; split <;> norm_num) (shield_nn _ _ _)
  split
  · rename_i hp
    rw [gate]
    split
    · rename_i hh
      change 1/4 < part (Real.log X) T at hh
      rw [thirdGate,if_pos (by linarith only [hh,ht.lower] : x.sum ≤ 3/4),shield,Lane.actual,
        sieve_prime_one (by norm_num) (by linarith only [hh]) hp,one_pow,one_mul]
      rw [mul_one]
      exact ht.here.2
    · rw [mul_zero]; exact hn
  · exact hn

theorem wide_prefix (h : RealColumn X Y) (hx : Real.log 3 / Real.log X < 1/4) :
    ranked (Real.log X) 3 Y (fun _ => 1) ≤ 6 *
      prefixSum (Real.log X) 2 Y (fun x T => thirdGate x * (shield (1/64)).actual (Real.log X) T) := by
  apply (all_six h hx).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [show 3 = 2+1 from rfl,ranked_prime h.sq h.log_pos,prefix_words h.sq,prefix_words h.sq]
  apply sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left (large_le (h.room hl)) (digits_prod _ _).le


#print axioms all_six
#print axioms large_le
#print axioms wide_prefix

end EHReflect.Resolution.Quadratic
