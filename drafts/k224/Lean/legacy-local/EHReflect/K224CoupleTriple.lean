import EHReflect.CoupleEnvelope
import EHReflect.CoupleMove
import EHReflect.CoupleSecond

/-! Induction on the length of the one unsplit block, leaving the total grade invariant. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

variable {A B : ℝ} {N : ℕ} {F : Word → ℝ}

theorem compare_triple (hB : 0 ≤ B)
    (h : ∀ l r a b, grade (node l r (a+b+1)) ≤ N →
       |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤ price A B (node l r (a+b+1)).length (a+b+1))
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1)) ≤ N) :
    |span F l r a b| ≤ price A B (node l r (a+b+1)).length (a+b+1) := by
  have aux (n : ℕ) : ∀ (l r : Word) (a b : ℕ), a+b+1=n → grade (node l r n) ≤ N →
      |span F l r a b| ≤ price A B (node l r n).length n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l r a b he hg
      subst n
      let P := price A B (node l r (a+b+1)).length (a+b+1)
      have hch : |∑ j ∈ range a, lhs F l r a b j| + |∑ j ∈ range b, rhs F l r a b j| ≤
          ((a:ℝ)+b)*P := by
        apply children a b P hB
        · intro j hj
          have hj' := mem_range.mp hj
          have hh : grade (node (l++[j]) r (a-1-j+b+1)) ≤ N := by
            rw [node_grade] at hg ⊢
            simp only [grade,List.sum_append,List.length_append,List.sum_cons,
              List.length_cons,List.sum_nil,List.length_nil] at hg ⊢
            omega
          refine (ih _ (by omega) _ _ _ _ rfl hh).trans ?_
          have hh' : (node (l++[j]) r (a-1-j+b+1)).length = (node l r (a+b+1)).length+1 := by
            simp only [node_len,List.length_append,List.length_cons,List.length_nil]
            omega
          rw [hh',Nat.cast_succ]
          refine (price_step hB A _ (Nat.succ_pos (a+b)) (Nat.succ_pos (a-1-j+b))).trans_eq ?_
          rw [show (↑(a+b+1):ℝ)-↑(a-1-j+b+1) = j+1 by
            apply sub_eq_iff_eq_add.mpr
            exact_mod_cast (by omega : a+b+1=j+1+(a-1-j+b+1)),Nat.cast_succ,Nat.cast_add]
        · intro j hj
          have hj' := mem_range.mp hj
          have hh : grade (node l ((b-1-j)::r) (a+j+1)) ≤ N := by
            rw [node_grade] at hg ⊢
            simp only [grade,List.sum_cons,List.length_cons] at hg ⊢
            omega
          refine (ih _ (by omega) _ _ _ _ rfl hh).trans ?_
          have hh' : (node l ((b-1-j)::r) (a+j+1)).length = (node l r (a+b+1)).length+1 := by
            simp only [node_len,List.length_cons]
            omega
          rw [hh',Nat.cast_succ]
          refine (price_step hB A _ (Nat.succ_pos (a+b)) (Nat.succ_pos (a+j))).trans_eq ?_
          rw [show (↑(a+b+1):ℝ)-↑(a+j+1) = b-(j:ℝ) by push_cast; ring,
            Nat.cast_succ,Nat.cast_add]
      have hp : 0 < (a:ℝ)+b+1 := by positivity
      change |span F l r a b| ≤ P
      apply le_of_mul_le_mul_left _ hp
      rw [← abs_of_pos hp,← abs_mul,identity,abs_of_pos hp]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      have h₀ := h l r a b hg
      change _ ≤ P at h₀
      linarith only [hch,h₀]
  exact aux _ l r a b rfl hg

#print axioms compare_triple
end EHReflect.Moments.Coupled
