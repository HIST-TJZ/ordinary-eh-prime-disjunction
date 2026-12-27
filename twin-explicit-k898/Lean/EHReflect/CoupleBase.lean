import EHReflect.MomentSource

/-! Compare two compositions which differ by one prescribed cut. All split defects are summed before taking absolute values. -/
noncomputable section
namespace EHReflect.Moments.Coupled
open Finset

def node (l r : Word) (p : ℕ) : Word := l ++ p :: r
def pair (l r : Word) (a b : ℕ) : Word := l ++ a :: b :: r
def span (F : Word → ℝ) (l r : Word) (a b : ℕ) : ℝ :=
  F (node l r (a+b+1)) - F (pair l r a b)

def piece (F : Word → ℝ) (l r : Word) (p j : ℕ) :=
  F (pair l r j (p-1-j)) - F (node l r p)
def jump (F : Word → ℝ) (l r : Word) (p : ℕ) :=
  ∑ j ∈ range p, piece F l r p j

theorem jump_zero (F : Word → ℝ) (l r : Word) : jump F l r 0 = 0 := by
  simp [jump]

theorem jump_succ (F : Word → ℝ) (l r : Word) (n : ℕ) :
    jump F l r (n+1) = ((n:ℝ)+1)*splitGap F l r n := by
  unfold jump piece pair node splitGap av child parent
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,
    mul_sub,mul_div_cancel₀ _ (by positivity)]
  simp

theorem node_grade (l r : Word) (p : ℕ) :
    grade (node l r p) = grade l + grade r + p + 1 := by
  simp only [node,grade,List.sum_append,List.length_append,List.sum_cons,List.length_cons]
  omega

theorem pair_grade (l r : Word) (a b : ℕ) :
    grade (pair l r a b) = grade (node l r (a+b+1)) := by
  simp only [node,pair,grade,List.sum_append,List.length_append,List.sum_cons,List.length_cons]
  omega

theorem node_len (l r : Word) (p : ℕ) :
    (node l r p).length = l.length+r.length+1 := by
  simp only [node,List.length_append,List.length_cons]
  omega

theorem pair_len (l r : Word) (a b : ℕ) :
    (pair l r a b).length = (node l r (a+b+1)).length+1 := by
  simp only [pair,node_len,List.length_append,List.length_cons]
  omega

#print axioms jump_zero
#print axioms jump_succ
#print axioms node_grade
#print axioms pair_grade
#print axioms node_len
#print axioms pair_len
end EHReflect.Moments.Coupled
