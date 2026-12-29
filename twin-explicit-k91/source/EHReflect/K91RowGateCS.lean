import EHReflect.K91RowCS
noncomputable section
namespace EHReflect.Arithmetic.Frozen91
open Finset Limit
theorem row_gate_cs91 {β X : Type*} (R : Row β X) (hR : R.Pos)
    (T T1 T2 : X→Prop) [DecidablePred T] [DecidablePred T1] [DecidablePred T2]
    (F G : X→ℝ) (gamma : ℝ) {A P : ℝ} (hA : 0≤A) (hP : 0≤P)
    (h1 : ∀ x,T x→T1 x) (h2 : ∀ x,T x→T2 x)
    (hprod : R.eval (fun x=>if T1 x then (F x)^2 else 0)≤A)
    (hpart : R.eval (fun x=>if T2 x then (G x)^2 else 0)≤P) :
    R.eval (fun x=>if T x then gamma*F x*|G x| else 0)≤Real.sqrt (gamma^2*A*P) := by
  let f := fun x=>if T x then gamma*F x else 0
  let g := fun x=>if T x then |G x| else 0
  have heq : (fun x=>f x*g x)=(fun x=>if T x then gamma*F x*|G x| else 0) := by
    funext x
    by_cases h : T x <;> simp [f,g,h]
  have hf := Row.mono hR (f:=fun x=>f x^2) (g:=gamma^2 • (fun x=>if T1 x then (F x)^2 else 0)) (fun z _=>by
    let x := R.point z
    change f x^2≤gamma^2*(if T1 x then (F x)^2 else 0)
    by_cases h : T x
    · simp [f,h,h1 x h,mul_pow]
    · simp only [f,if_neg h,zero_pow (by decide : 2≠0)]
      exact mul_nonneg (sq_nonneg _) (by split <;> positivity))
  rw [Row.smul] at hf
  have hf' := hf.trans (mul_le_mul_of_nonneg_left hprod (sq_nonneg gamma))
  have hg := Row.mono hR (f:=fun x=>g x^2) (g:=fun x=>if T2 x then (G x)^2 else 0) (fun z _=>by
    let x := R.point z
    change g x^2≤(if T2 x then (G x)^2 else 0)
    by_cases h : T x
    · simp [g,h,h2 x h,sq_abs]
    · simp only [g,if_neg h,zero_pow (by decide : 2≠0)]
      split <;> positivity)
  have hg' := hg.trans hpart
  have hn := Row.nonneg hR (f:=fun x=>g x^2) (fun _=>sq_nonneg _)
  have H := (row_weighted_cs91 R hR f g).trans (mul_le_mul hf' hg' hn (mul_nonneg (sq_nonneg _) hA))
  rw [heq] at H
  exact Real.le_sqrt_of_sq_le H
#print axioms row_gate_cs91
end EHReflect.Arithmetic.Frozen91
