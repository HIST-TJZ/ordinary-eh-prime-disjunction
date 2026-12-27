import EHReflect.GridEnergy

/-! The homogeneous Bernstein operator, with an unnormalized total and arbitrary count-lattice data. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def push (F : ℕ → ℝ) (j i : ℕ) := F (i+j)
def poly : ℕ → (ℕ → ℝ) → ℝ → ℝ → ℝ
  | 0, F, _, _ => F 0
  | D+1, F, x, y => y * poly D F x y + x * poly D (push F 1) x y

theorem push_swap (F : ℕ → ℝ) (i j : ℕ) :
    push (push F i) j = push (push F j) i := by
  funext x
  simp only [push,add_assoc,add_comm i j]

theorem push_one (F : ℕ → ℝ) (i : ℕ) :
    push F (i+1) = push (push F i) 1 := by
  funext x
  simp only [push,add_assoc]
  rw [add_comm i]

theorem poly_sub (D : ℕ) (F G : ℕ → ℝ) (x y : ℝ) :
    poly D (fun i => F i-G i) x y = poly D F x y - poly D G x y := by
  induction D generalizing F G with
  | zero => rfl
  | succ D ih =>
    have h : push (fun i => F i-G i) 1 = fun i => push F 1 i - push G 1 i := rfl
    rw [poly,h,ih,ih,poly,poly]
    ring

theorem poly_const (D : ℕ) (c x y : ℝ) :
    poly D (fun _ => c) x y = (x+y)^D*c := by
  induction D with
  | zero => simp [poly]
  | succ D ih =>
    rw [poly,show push (fun _ => c) 1 = (fun _ => c) by rfl,ih,pow_succ]
    ring

theorem pascal (D : ℕ) (g : ℕ → ℝ) :
    (∑ j ∈ range (D+2), ((D+1).choose j:ℝ)*g j) =
      ∑ j ∈ range (D+1), (D.choose j:ℝ)*(g j+g (j+1)) := by
  simp only [mul_add,sum_add_distrib]
  rw [sum_range_succ' (n:=D+1), sum_range_succ (n:=D) (f:=fun j => ((D+1).choose (j+1):ℝ)*g (j+1)),sum_range_succ (n:=D)
    (f:=fun j => (D.choose j:ℝ)*g (j+1)),sum_range_succ' (n:=D)
    (f:=fun j => (D.choose j:ℝ)*g j)]
  simp only [Nat.choose_self,Nat.choose_zero_right,Nat.choose_succ_succ,Nat.succ_eq_add_one,Nat.cast_add,add_mul,
    sum_add_distrib]
  ring

#print axioms push_swap
#print axioms push_one
#print axioms poly_sub
#print axioms poly_const
#print axioms pascal
end EHReflect.Grid
