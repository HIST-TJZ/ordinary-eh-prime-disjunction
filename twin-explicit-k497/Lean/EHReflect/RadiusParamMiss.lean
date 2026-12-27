import EHReflect.GridSeries
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set
variable {f : ℝ → ℝ} {d j n m : ℕ} {B x : ℝ} {F : ℕ → ℝ}
theorem shift_second_param (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J) (hx : x ∈ Icc (0:ℝ) 1) :
    curve m (fun i : ℕ => (offset d x i)^2) x ≤ ((J:ℝ)+1)/(d:ℝ) := by
  have h₁ := shift_mean hd hj x
  rw [offset_affine,affine] at h₁
  rw [offset_affine,quadratic,h₁]
  have h₂ : (j:ℝ) ≤ J := by exact_mod_cast h
  have hm : (m:ℝ)+j=d := by exact_mod_cast hj
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j)
  have h₄ := pow_le_one₀ hx.1 hx.2 (n:=2)
  have h₅ := mul_le_one₀ hx.2 (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
  field_simp
  rw [show ((J:ℝ)+1)*(d:ℝ)^2/d = ((J:ℝ)+1)*d by rw [div_eq_iff (by positivity)];ring]
  nlinarith only [congrArg (fun a : ℝ => (J:ℝ)*a) hm,hm,h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_nonneg (α:=ℝ) m)]

theorem sample_near_param (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J) (hx : x ∈ Icc (0:ℝ) 1)
    (hf : Jet (Icc 0 1) 2 B f)
    (he : ∀ i ≤ m, |F i-sample d f i| ≤ (J:ℝ)^2*B/d) :
    |f x-curve m F x| ≤ ((J:ℝ)+1)^2*B/d := by
  have hb := hf.nn
  have he' : ∀ i ≤ m, |F i-(f x+deriv f x*offset d x i)| ≤
      (J:ℝ)^2*B/d + B*(offset d x i)^2 := by
    intro i hi
    exact (abs_sub_le _ (sample d f i) _).trans
      (add_le_add (he i hi) (taylor hf hx (sample_in (by omega : i ≤ d) hd)))
  have hp := curve_dom (m:=m) (F:=F) (T:=fun i => f x+deriv f x*offset d x i)
    (H:=fun i => (J:ℝ)^2*B/d+B*(offset d x i)^2) hx he'
  rw [curve_add _ (fun _ => f x),curve_const,curve_scale,curve_add _ (fun _ => (J:ℝ)^2*B/d),
    curve_const,curve_scale,shift_mean hd hj] at hp
  have ht : |deriv f x * (-(j:ℝ)*x/d)| ≤ B*((J:ℝ)/(d:ℝ)) := by
    have hj' : (j:ℝ) ≤ J := by exact_mod_cast h
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_nonneg hx.1,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact mul_le_mul (hf.next.2.bound _ hx)
      (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2).trans hj')
      (Nat.cast_nonneg d)) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx.1) (Nat.cast_nonneg _)) hb
  rw [abs_sub_comm]
  have hs := mul_le_mul_of_nonneg_left (shift_second_param hd hj h hx) hb
  have hh := abs_sub_le (curve m F x) (f x+deriv f x*(-(j:ℝ)*x/d)) (f x)
  rw [add_sub_cancel_left] at hh
  have hu : 0 ≤ B/(d:ℝ) := by positivity
  simp only [div_eq_mul_inv] at hp ht hs hh hu ⊢
  nlinarith only [hp,ht,hs,hh,hu]

theorem cascade_approx_param (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J)
    (hf : Jet (Icc 0 1) (j+2) B f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Leibniz.D j f x-curve m (sample d (cascade d j f)) x| ≤ ((J:ℝ)+1)^2*B/d := by
  apply sample_near_param hd hj h hx (derivative_jet j 2 hf)
  intro i hi
  have hu : (i:ℝ)/d+(j:ℝ)/d ≤ 1 := by
    rw [← add_div,div_le_one (by positivity)]
    exact_mod_cast (by omega : i+j ≤ d)
  have he := cascade_bound hd (by omega : j ≤ d) hf (by positivity) hu
  have hh : (j:ℝ)^2 ≤ (J:ℝ)^2 := (pow_le_pow_left₀ (Nat.cast_nonneg j)
    (by exact_mod_cast h : (j:ℝ) ≤ J) 2)
  exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hf.nn)
    (Nat.cast_nonneg _))

theorem derivative_miss_param (hd : 0 < d) (hj : m+j=d) (hh : n ≤ m) {J : ℕ} (h : j+n ≤ J)
    (hf : Jet (Icc 0 1) (j+n+2) B f) :
    Jet (Icc 0 1) n (((J:ℝ)+1)^2*B/d) (fun x =>
      Leibniz.D j f x-curve m (sample d (cascade d j f)) x) := by
  induction n generalizing j m with
  | zero =>
    have hb := hf.nn
    exact ⟨by positivity,fun _ hx => cascade_approx_param hd hj (by omega) hf hx,
      (derivative_jet j 2 hf).cont.sub (curve_cont _ _)⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hb := hf.nn
      have hf' := derivative_jet j (n+3) (by
        rw [show j+(n+3) = j+(n+1)+2 by omega]
        exact hf : Jet (Icc 0 1) (j+(n+3)) B f)
      refine ⟨by positivity,fun _ hx =>
        cascade_approx_param hd hj (by omega) (jet_cut (by omega) hf) hx,
        fun x => Leibniz.D (j+1) f x-curve m (sample d (cascade d (j+1) f)) x,?_,
        ih (by omega) (by omega) (by omega) (jet_cut (by omega) hf)⟩
      intro x
      rw [cascade_next hj]
      exact (hf'.next.1 x).sub (curve_deriv m _ x)

theorem miss_jet_param (hd : 0 < d) (hn : n ≤ d) (hf : Jet (Icc 0 1) (n+2) B f) :
    Jet (Icc 0 1) n (((n:ℝ)+1)^2*B/d) (miss d f) := by
  have hu : Jet (Icc 0 1) (0+n+2) B f := by simpa using hf
  exact derivative_miss_param hd (show d+0=d by rfl) hn (by omega : 0+n≤n) hu


#print axioms shift_second_param
#print axioms miss_jet_param
end EHReflect.Grid
