import EHReflect.TaintCost

/-! Reflection is injective on the central interval. A bound
for a single nonnegative sequence gives all three bounds. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Classical

def peak (X n : ℕ) := max (tau n) (max (tau (X-n)) (tau (X+2-n)))

variable {X n : ℕ} {o : Mode}

theorem peak_pos (X n : ℕ) : 0 ≤ peak X n := (tau_nn n).trans (le_max_left _ _)
theorem peak_base (X n : ℕ) : tau n ≤ peak X n := le_max_left _ _
theorem peak_side (X n : ℕ) (s : Bool) : tau (reflected s X n) ≤ peak X n := by
  cases s
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem peak_both (o : Mode) (X n : ℕ) :
    tau (o.Y X n) ≤ peak X n ∧ tau (o.Z X n) ≤ peak X n := by
  cases o with
  | direct s => exact ⟨peak_base X n,peak_side X n (!s)⟩
  | reverse s d => exact ⟨peak_side X n s,peak_side X n (!s)⟩

theorem columns_range (o : Mode) (hX : 36 ≤ X) (hn : n ∈ ambient X) :
    o.Y X n ∈ Icc 1 X ∧ o.Z X n ∈ Icc 1 X := by
  have hh := normal_range hX (ambient_mem.mp hn).2
  cases o with
  | direct s => cases s; exact ⟨hh.1,hh.2.2⟩; exact ⟨hh.1,hh.2.1⟩
  | reverse s _ => cases s; exact ⟨hh.2.1,hh.2.2⟩; exact ⟨hh.2.2,hh.2.1⟩

theorem ambient_triple (hX : 36 ≤ X) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) :
    ∑ n ∈ ambient X, (f n + f (X-n) + f (X+2-n)) ≤ 3*∑ t ∈ Icc 1 X, f t := by
  have hh (b : ℕ) (hb : b = X ∨ b = X+2) :
      ∑ n ∈ ambient X, f (b-n) ≤ ∑ t ∈ Icc 1 X, f t := by
    have hi : Set.InjOn (fun n => b-n) (ambient X) := by
      intro a ha d hd he
      have ha' := (mem_Icc.mp (ambient_mem.mp ha).1).2
      have hd' := (mem_Icc.mp (ambient_mem.mp hd).1).2
      change b-a=b-d at he
      omega
    rw [← sum_image (f:=f) (g:=fun n => b-n) hi]
    apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => hf n)
    intro t ht
    obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
    have hu := normal_range hX (ambient_mem.mp hn).2
    rcases hb with rfl|rfl
    · exact hu.2.1
    · exact hu.2.2
  have ha := sum_le_sum_of_subset_of_nonneg (show ambient X ⊆ Icc 1 X from filter_subset _ _)
    (f:=f) (fun n _ _ => hf n)
  rw [sum_add_distrib,sum_add_distrib]
  linarith only [ha,hh X (Or.inl rfl),hh (X+2) (Or.inr rfl)]

theorem peak_moment (hX : 36 ≤ X) (j : ℕ) :
    ∑ n ∈ ambient X, peak X n ^ j ≤ 3*(X:ℝ)*logOne X^(2^j) := by
  rw [mul_assoc]
  refine le_trans ?_ ((ambient_triple hX (fun n => pow_nonneg (tau_nn n) j)).trans
    (mul_le_mul_of_nonneg_left (divisor_moment_le j X) (by norm_num)))
  apply sum_le_sum
  intro n _
  have ha := pow_nonneg (tau_nn n) j
  have hb := pow_nonneg (tau_nn (X-n)) j
  have hc := pow_nonneg (tau_nn (X+2-n)) j
  unfold peak
  rcases max_choice (tau n) (max (tau (X-n)) (tau (X+2-n))) with he|he <;> rw [he]
  · linarith
  rcases max_choice (tau (X-n)) (tau (X+2-n)) with he|he <;> rw [he] <;> linarith

theorem rejected_total (h : o.Band X 1) :
    ∑ n ∈ ambient X, reject X n ^ 2 ≤ 18*(X:ℝ)*(1/pre X)*logOne X := by
  have hn : ∀ n, 0 ≤ dirty X n := fun n => by rw [dirty]; split <;> norm_num
  refine le_trans ?_ (((ambient_triple h.ge hn).trans
    (mul_le_mul_of_nonneg_left (dirty_total h) (by norm_num))).trans (le_of_eq (by ring)))
  apply sum_le_sum
  intro n _
  unfold reject rejected dirty
  split_ifs <;> first | (norm_num; done) | tauto

#print axioms peak_moment
#print axioms rejected_total
end EHReflect.Arithmetic
