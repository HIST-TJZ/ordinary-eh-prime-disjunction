import EHReflect.GridTaylor

/-! A derivative order bounded by eight creates a bias of order B divided by the sampling degree. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set

variable {d m j : ℕ} {x B : ℝ} {f : ℝ → ℝ} {F : ℕ → ℝ}

theorem sample_near (hd : 0 < d) (hj : m+j=d) (h : j ≤ 8) (hx : x ∈ Icc (0:ℝ) 1)
    (hf : Jet (Icc 0 1) 2 B f)
    (he : ∀ i ≤ m, |F i-sample d f i| ≤ 64*B/d) :
    |f x-curve m F x| ≤ 128*B/d := by
  have hb := hf.nn
  have he' : ∀ i ≤ m, |F i-(f x+deriv f x*offset d x i)| ≤
      64*B/d + B*(offset d x i)^2 := by
    intro i hi
    exact (abs_sub_le _ (sample d f i) _).trans
      (add_le_add (he i hi) (taylor hf hx (sample_in (by omega : i ≤ d) hd)))
  have hp := curve_dom (m:=m) (F:=F) (T:=fun i => f x+deriv f x*offset d x i)
    (H:=fun i => 64*B/d+B*(offset d x i)^2) hx he'
  rw [curve_add _ (fun _ => f x),curve_const,curve_scale,curve_add _ (fun _ => 64*B/d),
    curve_const,curve_scale,shift_mean hd hj] at hp
  have ht : |deriv f x * (-(j:ℝ)*x/d)| ≤ B*(8/(d:ℝ)) := by
    have hj' : (j:ℝ) ≤ 8 := by exact_mod_cast h
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_nonneg hx.1,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact mul_le_mul (hf.next.2.bound _ hx)
      (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2).trans hj')
      (Nat.cast_nonneg d)) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx.1) (Nat.cast_nonneg _)) hb
  rw [abs_sub_comm]
  have hs := mul_le_mul_of_nonneg_left (shift_second hd hj h hx) hb
  have hh := abs_sub_le (curve m F x) (f x+deriv f x*(-(j:ℝ)*x/d)) (f x)
  rw [add_sub_cancel_left] at hh
  have hu : 0 ≤ B/(d:ℝ) := by positivity
  simp only [div_eq_mul_inv] at hp ht hs hh hu ⊢
  linarith only [hp,ht,hs,hh,hu]

#print axioms sample_near
end EHReflect.Grid
