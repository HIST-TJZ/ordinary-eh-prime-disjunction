import EHReflect.KernelNorm
import EHReflect.LogGap

/-! The one-dimensional harmonic quadrature discrepancy is bounded on
smooth functions independently of the scale. It commutes with differentiation. -/
noncomputable section
namespace EHReflect.Short
open Finset
variable {v x B : ℝ} {F : ℝ → ℝ} {k X : ℕ}

def rem (v : ℝ) (X : ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  harm v X ∅ (deriv F) x + v * F x

theorem rem_bound (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hF : Ends F)
    (h : SmoothCost (k+2) B F) (hx : 0 ≤ x) : |rem v X F x| ≤ 3*B := by
  have hp := zero_lt_one.trans_le hv
  let f := fun n : ℕ => F (x+part v n)
  let g := fun n : ℕ => deriv F (x+part v n) / n
  let u := fun n : ℕ => 1/(n:ℝ)
  have h₁ : f 1 = F x := by simp [f]
  have h₂ : f (X+1) = 0 := hF _ (by linarith [part_big hp hX (Nat.le_succ X)])
  have ht : ∑ i ∈ Icc 1 X, (f (i+1)-f i) = -F x := by
    rw [← Nat.Ico_succ_right,sum_Ico_sub f (Nat.succ_pos X),h₁,h₂,zero_sub]
  have he : rem v X F x = ∑ n ∈ Icc 1 X, (g n - v*(f (n+1)-f n)) := by
    rw [sum_sub_distrib,← mul_sum,ht,rem,harm,avoid_empty,mul_neg,sub_neg_eq_add]
  have hu : ∑ i ∈ Icc 1 X, (u i-u (i+1)) ≤ 1 := by
    simp only [← neg_sub (u (_+1)) (u _),sum_neg_distrib]
    rw [← Nat.Ico_succ_right,sum_Ico_sub u (Nat.succ_pos X)]
    have hn : 0 ≤ u (X+1) := by unfold u; positivity
    have ho : u 1 = 1 := by simp [u]
    linarith
  rw [he]
  have hb := h.nn
  refine (abs_sum_le_sum_abs _ _).trans <| le_trans ?_
    ((mul_le_mul_of_nonneg_left hu (show 0 ≤ 3*B by positivity)).trans (mul_one _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro n hn
  have hpos := (mem_Icc.mp hn).1
  obtain ⟨hl,hr⟩ := log_mesh hpos hp x
  simpa only [u,g,f,Nat.cast_add,Nat.cast_one] using
    mesh_error h (add_nonneg hx (part_nn hp n)) hv hpos hl hr

theorem rem_ends (hv : 0 < v) (hF : Ends F) (h : SmoothCost (k+1) B F) (X : ℕ) :
    Ends (rem v X F) := by
  intro x hx
  rw [rem,hF x hx,mul_zero,add_zero,harm]
  apply sum_eq_zero
  intro n _
  rw [hF.down h _ (hx.trans (le_add_of_nonneg_right (part_nn hv n))),zero_div]

theorem rem_deriv (h : SmoothCost (k+2) B F) (v : ℝ) (X : ℕ) (x : ℝ) :
    HasDerivAt (rem v X F) (rem v X (deriv F) x) x := by
  apply HasDerivAt.add _ ((h.d x).const_mul v)
  exact HasDerivAt.sum (A:=fun n : ℕ => fun y => deriv F (y+part v n)/n)
    (u:=avoid X ∅) (A':=fun n => deriv (deriv F) (x+part v n)/n)
    fun n _ => ((h.down.d _).comp_add_const x (part v n)).div_const (n:ℝ)

theorem rem_cost (hv : 1 ≤ v) (hX : v ≤ Real.log X) (hF : Ends F)
    (h : SmoothCost (k+2) B F) : SmoothCost k (3*B) (rem v X F) := by
  induction k generalizing F with
  | zero =>
    exact ⟨continuous_iff_continuousAt.mpr fun x => (rem_deriv h v X x).continuousAt,
      fun _ hx => rem_bound hv hX hF h hx⟩
  | succ k ih =>
    exact ⟨fun _ hx => rem_bound hv hX hF h hx,rem v X (deriv F),rem_deriv h v X,
      ih (hF.down h) h.down⟩

#print axioms rem_bound
#print axioms rem_cost
end EHReflect.Short
