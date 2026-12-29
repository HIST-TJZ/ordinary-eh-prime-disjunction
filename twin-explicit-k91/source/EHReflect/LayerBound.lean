import EHReflect.Bonferroni

/-! A product majorant for the last layer and the entire truncated tail. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {α : Type*} {P R : Finset α} {a : α → ℝ} {k : ℕ}

theorem subset_nn (h : ∀ p ∈ P, 0 ≤ a p) {S : Finset α} (hs : S ⊆ P) :
    0 ≤ ∏ p ∈ S, a p := prod_nonneg fun _ hp => h _ (hs hp)

theorem layers_cost [DecidableEq α] (h : ∀ p ∈ P, 0 ≤ a p) {V : Finset (Finset α)}
    (hs : V ⊆ P.powerset) (hk : ∀ S ∈ V, k ≤ S.card) :
    (2:ℝ)^k * (∑ S ∈ V, ∏ p ∈ S, a p) ≤ ∏ p ∈ P, (1+2*a p) := by
  rw [prod_one_add,mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs
    (f:=fun S => ∏ p ∈ S, 2*a p)
    (fun _ hS _ => prod_nonneg fun _ hp => mul_nonneg (by norm_num)
      (h _ (mem_powerset.mp hS hp))))
  apply sum_le_sum
  intro S hS
  rw [prod_mul_distrib,prod_const]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hk S hS))
    (subset_nn h (mem_powerset.mp (hs hS)))

theorem layer_bound [DecidableEq α] (h : ∀ p ∈ P, 0 ≤ a p) (k : ℕ) :
    (2:ℝ)^k * layer P k a ≤ ∏ p ∈ P, (1+2*a p) :=
  layers_cost h (filter_subset _ _) fun _ hS => (edge_mem.mp hS).2.ge

theorem incl_signed [DecidableEq α] (P : Finset α) (a : α → ℝ) :
    ∏ p ∈ P, (1-a p) = ∑ S ∈ P.powerset, (-1:ℝ)^S.card * ∏ p ∈ S, a p := by
  have hh : ∏ p ∈ P, (1-a p) = ∏ p ∈ P, (1+(-1)*a p) := by simp [sub_eq_add_neg]
  rw [hh,prod_one_add]
  simp only [prod_mul_distrib,prod_const]

theorem incl_bound [DecidableEq α] (h : ∀ p ∈ P, 0 ≤ a p) (k : ℕ) :
    (2:ℝ)^k * |(∏ p ∈ P, (1-a p)) - incl P k a| ≤ ∏ p ∈ P, (1+2*a p) := by
  have hd : deck P k ⊆ P.powerset := filter_subset _ _
  have ht : ∀ S ∈ P.powerset \ deck P k, k ≤ S.card := by
    intro S hS
    obtain ⟨ha,hb⟩ := mem_sdiff.mp hS
    exact le_of_not_ge fun h' => hb (deck_mem.mpr ⟨mem_powerset.mp ha,h'⟩)
  rw [incl_signed,incl,← sum_sdiff_eq_sub hd]
  refine le_trans ?_ (layers_cost h sdiff_subset ht)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (subset_nn h (mem_powerset.mp (mem_sdiff.mp hS).1))]

#print axioms incl_bound
#print axioms layer_bound
end EHReflect.Short
