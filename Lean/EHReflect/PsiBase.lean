import EHReflect.Explicit
import Mathlib.NumberTheory.VonMangoldt

/-! Prime powers of exponent at least two. A uniform count in every
progression will be obtained by counting pairs that coincide modulo q. -/
noncomputable section
namespace EHReflect.Psi
open Finset ArithmeticFunction Short

def proper (X : ℕ) := (range (X+1)).filter fun n => IsPrimePow n ∧ ¬Nat.Prime n

def R (X : ℕ) : ℝ := logOne X * (Real.log 2)⁻¹

theorem R_slow : Slow R := Slow.log.mul (Slow.constant _)

theorem R_pos (X : ℕ) : 0 < R X :=
  mul_pos (logOne_pos X) (inv_pos.mpr (Real.log_pos (by norm_num)))

theorem proper_card_le (X : ℕ) :
    (proper X).card ≤ Nat.sqrt X * Nat.log 2 X := by
  let P := (Icc 1 (Nat.sqrt X)) ×ˢ (Icc 1 (Nat.log 2 X))
  have hsub : proper X ⊆ P.image (fun t : ℕ × ℕ => t.1^t.2) := by
    intro n hn
    obtain ⟨hX,hpow,hn⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hl : p^k ≤ X := Nat.le_of_lt_succ (mem_range.mp hX)
    have h₂ : 2 ≤ k := by
      by_contra! h
      have h₁ : k = 1 := by omega
      exact hn (by simpa only [h₁,pow_one] using hp)
    have hs : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by
      rw [← sq]
      exact (Nat.pow_le_pow_right hp.pos h₂).trans hl)
    have he := Nat.le_log_of_pow_le (by decide : 1 < 2)
      ((Nat.pow_le_pow_left hp.two_le k).trans hl)
    exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.pos,hs⟩,
      mem_Icc.mpr ⟨hk,he⟩⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by
    simp [P,card_product,Nat.card_Icc]))

theorem proper_bound {X : ℕ} (hx : 1 ≤ X) :
    ((proper X).card:ℝ) ≤ Real.sqrt X * R X := by
  have hp : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have ht : (Nat.sqrt X:ℝ) ≤ Real.sqrt X := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hp.le,sq]
    exact_mod_cast Nat.sqrt_le X
  have he : ((2:ℝ)^Nat.log 2 X) ≤ X := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hl := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 X) he
  rw [Real.log_pow] at hl
  have hk : (Nat.log 2 X:ℝ) ≤ R X := by
    rw [R,← div_eq_mul_inv,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))]
    exact hl.trans (le_add_of_nonneg_left zero_le_one)
  have h₁ : ((proper X).card:ℝ) ≤ (Nat.sqrt X:ℝ) * (Nat.log 2 X:ℝ) := by
    exact_mod_cast proper_card_le X
  exact h₁.trans (mul_le_mul ht hk (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

def fibre (S : Finset ℕ) (q a : ℕ) := S.filter fun n => n % q = a

def psiAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ range (X+1), if n % q = a then vonMangoldt n else 0

theorem proper_upper (X : ℕ) (q a : ℕ) :
    |psiAP X q a - thetaAP X q a| ≤
      ((fibre (proper X) q a).card:ℝ) * logOne X := by
  rw [psiAP,thetaAP,← sum_sub_distrib,← nsmul_eq_mul,← sum_const]
  apply (abs_sum_le_sum_abs _ _).trans
  unfold fibre proper
  rw [sum_filter,sum_filter]
  apply sum_le_sum
  intro n hn
  have hn' := Nat.le_of_lt_succ (mem_range.mp hn)
  by_cases hc : n % q = a
  · by_cases hp : n.Prime
    · simp [hc,hp,vonMangoldt_apply_prime hp]
    by_cases hd : IsPrimePow n
    · have hne : n ≠ 0 := by rintro rfl; exact not_isPrimePow_zero hd
      have hm := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hne : (0:ℝ)<n)
        (show (n:ℝ) ≤ X by exact_mod_cast hn')
      have hu : vonMangoldt n ≤ logOne X :=
        vonMangoldt_le_log.trans (hm.trans (le_add_of_nonneg_left zero_le_one))
      simpa only [hc,hp,hd,not_false_eq_true,and_self,if_true,false_and,if_false,
        sub_zero,abs_of_nonneg vonMangoldt_nonneg] using hu
    · simp [hc,hd,hp,vonMangoldt_eq_zero_iff.mpr hd]
  · simp [hc]

#print axioms proper_bound
#print axioms proper_upper
end EHReflect.Psi
