import EHReflect.BoardEnd

/-! Normalization of ordered prime lists. -/
noncomputable section
namespace EHReflect.Arithmetic
open Finset Limit

abbrev Seq := List ℕ
def mean (n : ℕ) (f : Seq → ℝ) := (∑ t ∈ orders n, f t) / (orders n).card
def average (L : ℝ) (Y Z : ℕ) (f : Parts → Parts → ℝ) :=
  mean Y fun t => mean Z fun w => f (digits L t) (digits L w)

variable {n m : ℕ} {f g : Seq → ℝ}

theorem mean_congr (h : ∀ t ∈ orders n, f t = g t) : mean n f = mean n g :=
  congrArg (· / ((orders n).card : ℝ)) (sum_congr rfl h)

theorem mean_const (n : ℕ) (c : ℝ) : mean n (fun _ => c) = c := by
  rw [mean,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ (orders_pos n).ne']

theorem mean_eq (c : ℝ) (h : ∀ t ∈ orders n, f t = c) : mean n f = c :=
  (mean_congr (g:=fun _ => c) h).trans (mean_const n _)

theorem mean_mul (n : ℕ) (c : ℝ) (f : Seq → ℝ) :
    mean n (fun t => c * f t) = c * mean n f := by rw [mean,mean,← mul_sum,mul_div_assoc]

theorem mean_right (n : ℕ) (f : Seq → ℝ) (c : ℝ) :
    mean n (fun t => f t * c) = mean n f * c := by rw [mean,mean,← sum_mul,div_mul_eq_mul_div]

theorem mean_comm (n m : ℕ) (f : Seq → Seq → ℝ) :
    mean n (fun t => mean m (f t)) = mean m (fun u => mean n (fun t => f t u)) := by
  simp only [mean,← sum_div,div_div_eq_mul_div]
  rw [sum_comm]
  ring

namespace Board

theorem table_eval (D : Board) (f : Label → ℝ) :
    ∑ z ∈ D.table, D.norm z.1 * f z =
    D.scale * ∑ n ∈ D.domain, mean n fun t => mean (D.X-n) fun a =>
      mean (D.X+2-n) fun c => f ⟨n,t,a,c⟩ := by
  rw [table,sum_sigma,mul_sum]
  apply sum_congr rfl
  intro n _
  simp only [Finset.sum_product,norm,mean,← mul_sum,← sum_div]
  ring

theorem front_eval (D : Board) (s : Bool) (f : Parts → Parts → ℝ) :
    (D.front s).eval (fun w => f (first w) (last w)) =
    D.scale * ∑ n ∈ D.domain, (if (reflected s D.X n).Prime then
      Real.log (reflected s D.X n) else 0) * average D.L n (reflected (!s) D.X n) f := by
  let g := fun z : Label => (if (reflected s D.X z.1).Prime then
      Real.log (reflected s D.X z.1) else 0) * f (D.B z) (D.Y (!s) z)
  have he : (D.front s).eval (fun w => f (first w) (last w)) =
      ∑ z ∈ D.table, D.norm z.1 * g z := by
    apply sum_congr rfl
    intro z hz
    simp only [front_log hz,front_first,front_last,g]
    split <;> ring
  rw [he,table_eval]
  congr 1
  apply sum_congr rfl
  intro n _
  cases s <;> simp only [g,B,Y,middle,side,reflected,Bool.not_false,Bool.not_true,
    Bool.false_eq_true,if_true,if_false,average,mean_const,mean_mul]
#print axioms table_eval
#print axioms front_eval
end Board
end EHReflect.Arithmetic
