import EHReflect.K224CoupleTriple
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset
set_option maxHeartbeats 0

/-- Abstract solution of the actual three-jump identity. The potential is certified
    by a pointwise supersolution inequality, not by bounding individual jumps. -/
theorem compare_third_potential {F : Word→ℝ} {N : ℕ} {V J : ℕ→ℕ→ℕ→ℝ}
    (h : ∀ l r a b, grade (node l r (a+b+1))≤N →
      |jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)| ≤
      J (node l r (a+b+1)).length a b)
    (hV : ∀ r a b, J r a b +
      (∑ j∈range a, V (r+1) (a-1-j) b) +
      (∑ j∈range b, V (r+1) a j) ≤ (a+b+1:ℕ)*V r a b)
    (l r : Word) (a b : ℕ) (hg : grade (node l r (a+b+1))≤N) :
    |span F l r a b| ≤ V (node l r (a+b+1)).length a b := by
  have aux (n : ℕ) : ∀ (l r : Word) (a b : ℕ), a+b+1=n →
      grade (node l r n)≤N → |span F l r a b|≤V (node l r n).length a b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro l r a b he hg
      subst n
      let k := (node l r (a+b+1)).length
      have hleft : |∑ j∈range a, lhs F l r a b j| ≤ ∑ j∈range a, V (k+1) (a-1-j) b := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hh : grade (node (l++[j]) r (a-1-j+b+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_append,List.length_append,List.sum_cons,
            List.length_cons,List.sum_nil,List.length_nil] at hg ⊢
          omega
        have hr : (node (l++[j]) r (a-1-j+b+1)).length = k+1 := by
          dsimp [k]
          simp only [node_len,List.length_append,List.length_cons,List.length_nil]
          omega
        simpa only [lhs,hr] using ih _ (by omega) (l++[j]) r (a-1-j) b rfl hh
      have hright : |∑ j∈range b, rhs F l r a b j| ≤ ∑ j∈range b, V (k+1) a j := by
        apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum
        intro j hj
        have hj' := mem_range.mp hj
        have hh : grade (node l ((b-1-j)::r) (a+j+1)) ≤ N := by
          rw [node_grade] at hg ⊢
          simp only [grade,List.sum_cons,List.length_cons] at hg ⊢
          omega
        have hr : (node l ((b-1-j)::r) (a+j+1)).length = k+1 := by
          dsimp [k]
          simp only [node_len,List.length_cons]
          omega
        simpa only [rhs,hr] using ih _ (by omega) l ((b-1-j)::r) a j rfl hh
      have hp : 0 < (a:ℝ)+b+1 := by positivity
      apply le_of_mul_le_mul_left _ hp
      rw [←abs_of_pos hp,←abs_mul,identity,abs_of_pos hp]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      have hjump := h l r a b hg
      have hv := hV k a b
      push_cast at hv
      change _ ≤ J k a b at hjump
      change _ ≤ ((a:ℝ)+b+1)*V k a b
      linarith only [hleft,hright,hjump,hv]
  exact aux _ l r a b rfl hg

#print axioms compare_third_potential
end EHReflect.Moments.Coupled
