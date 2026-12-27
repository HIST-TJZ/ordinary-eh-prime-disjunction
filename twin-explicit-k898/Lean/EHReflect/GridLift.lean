import EHReflect.GridPoly

/-! Expand a newly added cell in either of the two variables. Its choice either shifts the count or leaves it unchanged. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments

def left (u : Bool) (x h : ℝ) := if u then x+h else x
def right (u : Bool) (y h : ℝ) := if u then y else y+h
def inc (u : Bool) (j : ℕ) := if u then j else 0

theorem lift_cell (D : ℕ) (F : ℕ → ℝ) (x y h : ℝ) (u : Bool) :
    poly D F (left u x h) (right u y h) =
      ∑ j ∈ range (D+1), (D.choose j:ℝ) * (h^j * poly (D-j) (push F (inc u j)) x y) := by
  induction D generalizing F with
  | zero => simp [poly,inc,push]
  | succ D ih =>
    rw [poly,ih,ih,pascal,mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intro j hj
    have := mem_range.mp hj
    rw [show D+1-j=D-j+1 by omega, Nat.add_sub_add_right,poly,pow_succ,
      push_swap F 1 (inc u j)]
    cases u
    · simp only [left,right,inc,Bool.false_eq_true,if_false]
      ring
    · simp only [left,right,inc,if_true,push_one F j]
      ring

theorem lift_gap (D : ℕ) (F : ℕ → ℝ) (x y h : ℝ) :
    poly D F x (y+h) - poly D F (x+h) y =
      ∑ j ∈ range (D+1), (D.choose j:ℝ) * (h^j * poly (D-j) (step F j) x y) := by
  change poly D F (left false x h) (right false y h) -
    poly D F (left true x h) (right true y h) = _
  rw [lift_cell,lift_cell,← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j _
  rw [← mul_sub,← mul_sub,← poly_sub]
  rfl

#print axioms lift_cell
#print axioms lift_gap
end EHReflect.Grid
