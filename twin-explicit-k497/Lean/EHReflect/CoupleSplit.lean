import EHReflect.CoupleBase

/-! Match each cut other than the prescribed one on the two compositions. On the prescribed cut the remaining discrepancy vanishes. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

variable (F : Word → ℝ) (l r : Word) (a b : ℕ)

def lhs (j : ℕ) := span F (l++[j]) r (a-1-j) b
def rhs (j : ℕ) := span F l ((b-1-j)::r) a j

theorem left_cut {j : ℕ} (hj : j < a) :
    piece F l r (a+b+1) j =
      piece F l (b::r) a j + lhs F l r a b j - span F l r a b := by
  simp only [lhs,piece,span,node,pair,List.append_assoc,List.cons_append,List.nil_append]
  rw [show a+b+1-1-j=a-1-j+b+1 by omega]
  ring

theorem right_cut {j : ℕ} (hj : j < b) :
    piece F l r (a+b+1) (a+1+j) =
      piece F (l++[a]) r b j + rhs F l r a b j - span F l r a b := by
  simp only [rhs,piece,span,node,pair,List.append_assoc,List.cons_append,List.nil_append]
  rw [show a+b+1-1-(a+1+j)=b-1-j by omega,show a+1+j=a+j+1 by omega]
  ring

theorem hit : piece F l r (a+b+1) a = -span F l r a b := by
  rw [piece,show a+b+1-1-a=b by omega,span,neg_sub]

theorem split_range (f : ℕ → ℝ) :
    (∑ j ∈ range (a+b+1), f j) =
       (∑ j ∈ range a, f j) + f a + ∑ j ∈ range b, f (a+1+j) := by
  rw [show a+b+1=a+1+b by omega, sum_range_add, sum_range_succ]

theorem identity :
    ((a:ℝ)+b+1) * span F l r a b =
       jump F l (b::r) a + jump F (l++[a]) r b - jump F l r (a+b+1)
        + (∑ j ∈ range a, lhs F l r a b j) + ∑ j ∈ range b, rhs F l r a b j := by
  have h₁ := sum_congr (rfl : range a = range a)
    (fun j hj => left_cut F l r a b (mem_range.mp hj))
  have h₂ := sum_congr (rfl : range b = range b)
    (fun j hj => right_cut F l r a b (mem_range.mp hj))
  unfold jump
  rw [split_range a b, hit,h₁,h₂]
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  ring

#print axioms left_cut
#print axioms right_cut
#print axioms hit
#print axioms split_range
#print axioms identity
end EHReflect.Moments.Coupled
