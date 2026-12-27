import EHReflect.CentralSum

/-! Counting the discarded integers before weights. We can afford
a logarithm in the square-divisor sum. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

def dirty (X t : ℕ) : ℝ := if tainted X t then 1 else 0
def reject (X n : ℕ) : ℝ := if rejected X n then 1 else 0

variable {X p : ℕ} {o : Mode}

theorem count_dvd (X : ℕ) (hp : 0 < p) :
    ∑ n ∈ Icc 1 X, divides p n ≤ X * (1/(p:ℝ)) := by
  have he : (∑ n ∈ Icc 1 X, divides p n) = ∑ i ∈ range X, divides p (i+1) := by
    symm
    apply sum_bij (fun i _ => i+1)
    · intro i hi
      exact mem_Icc.mpr ⟨by omega,mem_range.mp hi⟩
    · intro _ _ _ _ e; omega
    · intro n hn
      rw [mem_Icc] at hn
      exact ⟨n-1,mem_range.mpr (by omega),by omega⟩
    · intro _ _; rfl
  rw [he]
  simp only [divides]
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples,mul_one,mul_one_div,
    le_div_iff₀' (by exact_mod_cast hp : (0:ℝ)<p)]
  exact_mod_cast Nat.mul_div_le X p

theorem divides_nn (p n : ℕ) : 0 ≤ divides p n := by rw [divides]; split <;> norm_num

theorem every_dirty (X t : ℕ) :
    dirty X t ≤ (∑ p ∈ primes X, divides (p*p) t) +
      ∑ p ∈ exceptional X 1, divides p t := by
  have h₁ := sum_nonneg (s:=primes X) (fun p _ => divides_nn (p*p) t)
  have h₂ := sum_nonneg (s:=exceptional X 1) (fun p _ => divides_nn p t)
  rw [dirty]
  split
  · rename_i h
    obtain ⟨p,hp,hd,he|he⟩ := h
    · refine le_trans ?_ (le_add_of_nonneg_right h₂)
      exact (show (1:ℝ) ≤ divides (p*p) t by rw [divides,if_pos he]).trans
        (single_le_sum (fun q _ => divides_nn (q*q) t) hp)
    · refine le_trans ?_ (le_add_of_nonneg_left h₁)
      have hh : p ∈ exceptional X 1 := mem_filter.mpr ⟨hp,by simpa using he⟩
      exact (show (1:ℝ) ≤ divides p t by rw [divides,if_pos hd]).trans
        (single_le_sum (fun q _ => divides_nn q t) hh)
  · exact add_nonneg h₁ h₂

theorem square_dvd_le (X : ℕ) :
    (∑ p ∈ primes X, ∑ n ∈ Icc 1 X, divides (p*p) n) ≤
      X * (1/(pre X:ℝ)) * logOne X := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (prime_recip X) (by positivity))
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  have hh := large_mem.mp hp
  refine (count_dvd X (Nat.mul_pos hh.1.pos hh.1.pos)).trans ?_
  rw [Nat.cast_mul,← one_div_mul_one_div,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (by exact_mod_cast pre_pos X) (by exact_mod_cast hh.2.2.le))
    (by positivity)) (by positivity)

theorem dirty_total (h : o.Band X 1) :
    ∑ n ∈ Icc 1 X, dirty X n ≤ 6*(X:ℝ)*(1/pre X)*logOne X := by
  refine (sum_le_sum fun n _ => every_dirty X n).trans ?_
  rw [sum_add_distrib,sum_comm,sum_comm (s:=Icc 1 X)]
  have hh : (∑ p ∈ exceptional X 1, ∑ n ∈ Icc 1 X, divides p n) ≤
      5*logOne X*(X*(1/(pre X:ℝ))) := by
    have ha := h.exceptional_card.trans (show 5*Real.log X ≤ 5*logOne X by unfold logOne; linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro p hp
    have he := large_mem.mp (mem_filter.mp hp).1
    exact (count_dvd X he.1.pos).trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le h.window.pos (by exact_mod_cast he.2.2.le)) (by positivity))
  linarith only [hh,square_dvd_le X]

#print axioms dirty_total
end EHReflect.Arithmetic
