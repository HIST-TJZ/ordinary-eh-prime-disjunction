import EHReflect.LaneWidth
import EHReflect.ActualEstimate
import EHReflect.RatioLimit

/-! A coefficient check directly in terms of the profile supports.
It is enough to verify it for a nonzero outer weight. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Finset Pack Opened

variable {o : Mode} {X k : ℕ} {K : Finset ℕ} {J : Test} {M δ : ℝ}

def Local (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) (δ M : ℝ) :=
  ∀ x : Parts, x.length = k → inBox x → ∀ p ∈ K, J.weight x p ≠ 0 →
    ∃ A B a b : ℝ, (J.left x p).Controls A a ∧ (J.right x p).Controls B b ∧
      |J.weight x p| * (A*B) ≤ M ∧ x.sum + coord X p + a + b ≤ 1-o.loss-δ

theorem Local.short (h : J.Local o X k K δ M) (hl : 0 < Real.log X)
    (hk : K ⊆ insert 1 (primes X)) (hm : 0 ≤ M) :
    J.ShortTest o X k K δ M := by
  refine ⟨hk,hm,?_,?_⟩
  · intro z hi
    obtain ⟨hw,hp,_,_⟩ := expansion_mem.mp hi
    obtain ⟨hx,hb⟩ := digit_box hl hw
    let x := digits (Real.log X) z.1
    by_cases he : J.weight x z.2.1 = 0
    · simpa only [coeff,show J.weight (digits (Real.log X) z.1) z.2.1 = 0 from he,
        mul_zero,zero_mul,abs_zero] using hm
    obtain ⟨A,B,a,b,ha,hc,hd,_⟩ := h x hx hb _ hp he
    have hh := mul_le_mul (ha.bound _ hl z.2.2.1) (hc.bound _ hl z.2.2.2)
      (abs_nonneg _) ha.nn
    have hx' : |x.prod| ≤ 1 := by rw [abs_of_pos (digits_prod _ _)]; exact inBox_prod hb
    simp only [coeff,abs_mul]
    exact (mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) hx') hh
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)).trans hd
  · intro m z hz he
    obtain ⟨hw,hp,hu,hv⟩ := expansion_mem.mp (live_mem.mp hz).1
    obtain ⟨hx,hb⟩ := digit_box hl hw
    simp only [coeff] at he
    have hn := right_ne_zero_of_mul (left_ne_zero_of_mul he)
    have ht := right_ne_zero_of_mul he
    obtain ⟨A,B,a,b,ha,hc,_,hd⟩ := h _ hx hb _ hp hn
    have h₁ := ha.support _ hl _ (slots_prime hu) (left_ne_zero_of_mul ht)
    have h₂ := hc.support _ hl _ (slots_prime hv) (right_ne_zero_of_mul ht)
    apply (div_le_iff₀ hl).mp
    rw [← show coord X (Short.val ((expansion X k K).supp z)) =
      Real.log (Short.val ((expansion X k K).supp z)) / Real.log X from rfl,width_eq hl hz]
    exact (add_le_add (add_le_add le_rfl h₁) h₂).trans hd

#print axioms Local.short
end EHReflect.Arithmetic.Test
