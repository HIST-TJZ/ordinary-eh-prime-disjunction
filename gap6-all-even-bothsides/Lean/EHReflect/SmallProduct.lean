import EHReflect.LayerBound
import EHReflect.SubsetMass
import EHReflect.Roots
import EHReflect.Rapid

/-! Exact small-prime products and uniform logarithmic majorants. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter

def risk (X p : ℕ) := excluded X p / ((p:ℝ)-1)
def smallProduct (X : ℕ) := ∏ p ∈ Short.below (pre X), (1-risk X p)
def productBudget (X : ℕ) := (18*logOne X)^5
def smallTail (X : ℕ) := productBudget X / (2:ℝ)^(layers X)

variable {X p : ℕ}

theorem risk_nn (X : ℕ) (hp : p.Prime) : 0 ≤ risk X p :=
  div_nonneg (excluded_bounds X p).1 (sub_nonneg.mpr (by exact_mod_cast hp.pos))

theorem risk_bound (h : 2 ∣ X) (hp : p.Prime) :
    0 < 1-risk X p ∧ (1-risk X p)⁻¹ ≤ 1+5/(p:ℝ) ∧ 1+2*risk X p ≤ 1+5/(p:ℝ) := by
  have hp' : (0:ℝ) < p := by exact_mod_cast hp.pos
  rcases lt_or_ge p 5 with hl|hl
  · have h4 : p ≠ 4 := by intro e; exact (by decide : ¬Nat.Prime 4) (e ▸ hp)
    rcases (show p = 2 ∨ p = 3 by have := hp.two_le; omega) with h2|h3
    · subst p
      norm_num [risk,excluded_small h hp hl]
    · subst p
      by_cases hz : X%3 = 0 <;> norm_num [risk,excluded_small h hp hl,hz]
  have h₅ : (5:ℝ) ≤ p := by exact_mod_cast hl
  have h₁ : 0 < (p:ℝ)-1 := by linarith
  have h₂ : risk X p ≤ 2/((p:ℝ)-1) :=
    div_le_div_of_nonneg_right (excluded_bounds X p).2 h₁.le
  have h₃ : 0 < 1-2/((p:ℝ)-1) := sub_pos.mpr ((div_lt_one h₁).mpr (by linarith))
  have h₄ : 0 < 1-risk X p := h₃.trans_le (sub_le_sub_left h₂ _)
  refine ⟨h₄,?_,?_⟩
  · rw [← one_div]
    refine (one_div_le_one_div_of_le h₃ (sub_le_sub_left h₂ (1:ℝ))).trans ?_
    rw [div_le_iff₀ h₃]
    field_simp
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  · refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂
      (by norm_num : (0:ℝ) ≤ 2))) ?_
    rw [add_le_add_iff_left,← mul_div_assoc,div_le_div_iff₀ h₁ hp']
    linarith

theorem small_pos (h : 2 ∣ X) : 0 < smallProduct X :=
  prod_pos fun _ he => (risk_bound h (prime_below _ _ he)).1

theorem base_product_bound (hw : Window X (pre X)) :
    ∏ p ∈ Short.below (pre X), (1+5/(p:ℝ)) ≤ productBudget X := by
  simpa only [Nat.cast_ofNat,productBudget] using
    euler_power (prime_below (pre X)) (X:=X) (fun _ he => (below_mem.mp he).2.trans hw.le) 5

theorem small_inv_le (h : 2 ∣ X) (hw : Window X (pre X)) :
    (smallProduct X)⁻¹ ≤ productBudget X := by
  rw [smallProduct,← prod_inv_distrib]
  refine le_trans ?_ (base_product_bound hw)
  exact prod_le_prod (fun _ he => (inv_pos.mpr (risk_bound h (prime_below _ _ he)).1).le)
    fun _ he => (risk_bound h (prime_below _ _ he)).2.1

theorem small_both (h : 2 ∣ X) (hw : Window X (pre X)) :
    |smallProduct X - incl (Short.below (pre X)) (layers X) (risk X)| ≤ smallTail X ∧
    layer (Short.below (pre X)) (layers X) (risk X) ≤ smallTail X := by
  have hn := fun p he => risk_nn X (prime_below (pre X) p he)
  have hh : ∏ p ∈ Short.below (pre X), (1+2*risk X p) ≤ productBudget X := by
    refine le_trans ?_ (base_product_bound hw)
    exact prod_le_prod (fun _ he => add_nonneg zero_le_one (mul_nonneg (by norm_num) (hn _ he)))
      fun _ he => (risk_bound h (prime_below _ _ he)).2.2
  have h₁ : 0 < (2:ℝ)^layers X := by positivity
  exact ⟨(le_div_iff₀' h₁).mpr ((incl_bound hn _).trans hh),
    (le_div_iff₀' h₁).mpr ((layer_bound hn _).trans hh)⟩

theorem product_slow : Slow productBudget :=
  ((Slow.constant 18).mul Slow.log).pow 5

theorem tail_rapid : Rapid smallTail := by
  have ht : Rapid (fun X => productBudget X * (1/(pre X:ℝ))) :=
    product_slow.times Rapid.preInv
  apply ht.mono
  filter_upwards [depth_top.eventually (eventually_ge_atTop 1)] with X hX
  have hh : (pre X:ℝ) ≤ (2:ℝ)^layers X := by
    rw [pre,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num)
      (show depth X ≤ layers X by rw [layers,pow_two]; exact Nat.le_mul_of_pos_left _ hX)
  rw [smallTail,← div_eq_mul_one_div,abs_div,abs_div,abs_of_pos (by positivity : 0 < (2:ℝ)^layers X),
    Nat.abs_cast]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by exact_mod_cast pre_pos X) hh

#print axioms small_inv_le
#print axioms small_both
#print axioms tail_rapid
end EHReflect.Arithmetic
