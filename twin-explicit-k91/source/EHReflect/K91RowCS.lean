import EHReflect.MassRows
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Sqrt
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Finset Limit
theorem row_weighted_cs91 {β X : Type*} (R : Row β X) (hR : R.Pos) (F G : X→ℝ) :
    (R.eval (fun x=>F x*G x))^2≤R.eval (fun x=>(F x)^2)*R.eval (fun x=>(G x)^2) := by
  let A := fun z=>Real.sqrt (R.w z)*F (R.point z)
  let B := fun z=>Real.sqrt (R.w z)*G (R.point z)
  have h := Finset.sum_mul_sq_le_sq_mul_sq R.tab A B
  have h1 : (∑ z∈R.tab,A z*B z)=R.eval (fun x=>F x*G x) := by
    unfold Row.eval
    apply sum_congr rfl
    intro z hz
    dsimp [A,B]
    rw [mul_mul_mul_comm,←pow_two,Real.sq_sqrt (hR z hz)]
  have h2 : (∑ z∈R.tab,(A z)^2)=R.eval (fun x=>(F x)^2) := by
    unfold Row.eval
    apply sum_congr rfl
    intro z hz
    dsimp [A]
    rw [mul_pow,Real.sq_sqrt (hR z hz)]
  have h3 : (∑ z∈R.tab,(B z)^2)=R.eval (fun x=>(G x)^2) := by
    unfold Row.eval
    apply sum_congr rfl
    intro z hz
    dsimp [B]
    rw [mul_pow,Real.sq_sqrt (hR z hz)]
  rw [h1,h2,h3] at h
  exact h

#print axioms row_weighted_cs91
end EHReflect.Arithmetic.Frozen91
