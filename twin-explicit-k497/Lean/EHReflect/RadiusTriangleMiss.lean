import EHReflect.RadiusParamMiss
noncomputable section
namespace EHReflect.Grid
open Finset Moments Resolution Set
variable {f : ℝ → ℝ} {d j n m : ℕ} {B x : ℝ} {F : ℕ → ℝ}

def trianglePrice (n : ℕ) : ℝ := ((n:ℝ)+1)*((n:ℝ)+2)/2

theorem partial_error_triangle {j B d u v z : ℝ} (hd : 0 < d) (hj : 0 ≤ j) (hj' : j ≤ d)
    (hb : 0 ≤ B) (h₁ : |u-v| ≤ j*(j+1)/2*B/d) (h₂ : |v-z| ≤ B/d) (h₃ : |z| ≤ B) :
    |(1-j/d)*u-z| ≤ (j+1)*(j+2)/2*B/d := by
  have hp := div_nonneg hj hd.le
  have hk := sub_nonneg.mpr ((div_le_one hd).mpr hj')
  have h : |u-z| ≤ j*(j+1)/2*B/d+B/d := (abs_sub_le _ v _).trans (add_le_add h₁ h₂)
  rw [show (1-j/d)*u-z=(1-j/d)*(u-z)-(j/d)*z by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hp]
  refine (add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hp)).trans h)
    (mul_le_mul_of_nonneg_left h₃ hp)).trans_eq (by ring)
theorem cascade_bound_triangle (hd : 0 < d) (hj : j ≤ d)
    (hf : Jet (Icc 0 1) (j+2) B f) {x : ℝ} (hx : 0 ≤ x)
    (hu : x+(j:ℝ)/d ≤ 1) :
    |cascade d j f x-Leibniz.D j f x| ≤ (j:ℝ)*((j:ℝ)+1)/2*B/d := by
  induction j generalizing f x with
  | zero => simp [cascade,Leibniz.D]
  | succ j ih =>
    have hj' : j ≤ d := by omega
    have ht : Jet (Icc 0 1) (j+2) B (deriv f) := hf.next.2
    obtain ⟨z,hz,he⟩ := cascade_step (j:=j) (x:=x) hd hj' hf.next.1
    rw [Nat.cast_succ,add_div] at hu
    have h₀ : 0 ≤ (j:ℝ)/d := by positivity
    have hl : z+(j:ℝ)/d ≤ 1 := by linarith only [hz.2,hu]
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx,by linarith only [hl,hz.1,h₀]⟩
    have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hx.trans hz.1.le,by linarith only [hl,h₀]⟩
    have hg := derivative_jet j 2 ht
    have hh := lipschitz hg.next.1 hg.next.2.bound hx' hz'
    rw [abs_of_pos (sub_pos.mpr hz.1)] at hh
    rw [he,← Leibniz.Dnext,Nat.cast_succ]
    rw [show ((j:ℝ)+1+1)=(j:ℝ)+2 by ring]
    apply partial_error_triangle (by positivity) (Nat.cast_nonneg _) (by exact_mod_cast hj') hf.nn
      (ih hj' ht hz'.1 hl) _ (hg.bound _ hx')
    exact hh.trans ((mul_le_mul_of_nonneg_left (show z-x ≤ 1/d by linarith only [hz.2])
      hf.nn).trans_eq (by ring))

theorem shift_second_triangle (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J) (hD : J^2≤d) (hx : x ∈ Icc (0:ℝ) 1) :
    curve m (fun i : ℕ => (offset d x i)^2) x ≤ 2/(d:ℝ) := by
  have h₁ := shift_mean hd hj x
  rw [offset_affine,affine] at h₁
  rw [offset_affine,quadratic,h₁]
  have h₂ : (j:ℝ) ≤ J := by exact_mod_cast h
  have hm : (m:ℝ)+j=d := by exact_mod_cast hj
  have h₃ : (j:ℝ)^2≤d := ((pow_le_pow_left₀ (Nat.cast_nonneg _) h₂ 2).trans (by exact_mod_cast hD))
  have h₄ := pow_le_one₀ hx.1 hx.2 (n:=2)
  have h₅ := mul_le_one₀ hx.2 (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
  field_simp
  rw [show 2*(d:ℝ)^2/d = 2*d by rw [div_eq_iff (by positivity)];ring]
  nlinarith only [hm,h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) (Nat.cast_nonneg (α:=ℝ) m)]

theorem sample_near_triangle (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J) (hD : J^2≤d) (hx : x ∈ Icc (0:ℝ) 1)
    (hf : Jet (Icc 0 1) 2 B f)
    (he : ∀ i ≤ m, |F i-sample d f i| ≤ (J:ℝ)*((J:ℝ)+1)/2*B/d) :
    |f x-curve m F x| ≤ (trianglePrice J+1)*B/d := by
  have hb := hf.nn
  have he' : ∀ i ≤ m, |F i-(f x+deriv f x*offset d x i)| ≤
      (J:ℝ)*((J:ℝ)+1)/2*B/d + B*(offset d x i)^2 := by
    intro i hi
    exact (abs_sub_le _ (sample d f i) _).trans
      (add_le_add (he i hi) (taylor hf hx (sample_in (by omega : i ≤ d) hd)))
  have hp := curve_dom (m:=m) (F:=F) (T:=fun i => f x+deriv f x*offset d x i)
    (H:=fun i => (J:ℝ)*((J:ℝ)+1)/2*B/d+B*(offset d x i)^2) hx he'
  rw [curve_add _ (fun _ => f x),curve_const,curve_scale,curve_add _ (fun _ => (J:ℝ)*((J:ℝ)+1)/2*B/d),
    curve_const,curve_scale,shift_mean hd hj] at hp
  have ht : |deriv f x * (-(j:ℝ)*x/d)| ≤ B*((J:ℝ)/(d:ℝ)) := by
    have hj' : (j:ℝ) ≤ J := by exact_mod_cast h
    rw [abs_mul,abs_div,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) j),
      abs_of_nonneg hx.1,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    exact mul_le_mul (hf.next.2.bound _ hx)
      (div_le_div_of_nonneg_right ((mul_le_of_le_one_right (Nat.cast_nonneg _) hx.2).trans hj')
      (Nat.cast_nonneg d)) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) hx.1) (Nat.cast_nonneg _)) hb
  rw [abs_sub_comm]
  have hs := mul_le_mul_of_nonneg_left (shift_second_triangle hd hj h hD hx) hb
  have hh := abs_sub_le (curve m F x) (f x+deriv f x*(-(j:ℝ)*x/d)) (f x)
  rw [add_sub_cancel_left] at hh
  have hu : 0 ≤ B/(d:ℝ) := by positivity
  simp only [div_eq_mul_inv] at hp ht hs hh hu ⊢
  unfold trianglePrice
  nlinarith only [hp,ht,hs,hh,hu]

theorem cascade_approx_triangle (hd : 0 < d) (hj : m+j=d) {J : ℕ} (h : j ≤ J) (hD : J^2≤d)
    (hf : Jet (Icc 0 1) (j+2) B f) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    |Leibniz.D j f x-curve m (sample d (cascade d j f)) x| ≤ (trianglePrice J+1)*B/d := by
  apply sample_near_triangle hd hj h hD hx (derivative_jet j 2 hf)
  intro i hi
  have hu : (i:ℝ)/d+(j:ℝ)/d ≤ 1 := by
    rw [← add_div,div_le_one (by positivity)]
    exact_mod_cast (by omega : i+j ≤ d)
  have he := cascade_bound_triangle hd (by omega : j ≤ d) hf (by positivity) hu
  have hh : (j:ℝ)*((j:ℝ)+1)/2 ≤ (J:ℝ)*((J:ℝ)+1)/2 := by
    have h1 : (j:ℝ)≤J := by exact_mod_cast h
    nlinarith only [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) J,mul_nonneg (sub_nonneg.mpr h1) (add_nonneg (Nat.cast_nonneg (α:=ℝ) j) (Nat.cast_nonneg (α:=ℝ) J))]
  exact he.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh hf.nn)
    (Nat.cast_nonneg _))

theorem derivative_miss_triangle (hd : 0 < d) (hj : m+j=d) (hh : n ≤ m) {J : ℕ} (h : j+n ≤ J) (hD : J^2≤d)
    (hf : Jet (Icc 0 1) (j+n+2) B f) :
    Jet (Icc 0 1) n ((trianglePrice J+1)*B/d) (fun x =>
      Leibniz.D j f x-curve m (sample d (cascade d j f)) x) := by
  induction n generalizing j m with
  | zero =>
    have hb := hf.nn
    exact ⟨by unfold trianglePrice; positivity,fun _ hx => cascade_approx_triangle hd hj (by omega) hD hf hx,
      (derivative_jet j 2 hf).cont.sub (curve_cont _ _)⟩
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      have hb := hf.nn
      have hf' := derivative_jet j (n+3) (by
        rw [show j+(n+3) = j+(n+1)+2 by omega]
        exact hf : Jet (Icc 0 1) (j+(n+3)) B f)
      refine ⟨by unfold trianglePrice; positivity,fun _ hx =>
        cascade_approx_triangle hd hj (by omega) hD (jet_cut (by omega) hf) hx,
        fun x => Leibniz.D (j+1) f x-curve m (sample d (cascade d (j+1) f)) x,?_,
        ih (by omega) (by omega) (by omega) (jet_cut (by omega) hf)⟩
      intro x
      rw [cascade_next hj]
      exact (hf'.next.1 x).sub (curve_deriv m _ x)

theorem miss_jet_triangle (hd : 0 < d) (hn : n ≤ d) (hD : n^2≤d) (hf : Jet (Icc 0 1) (n+2) B f) :
    Jet (Icc 0 1) n ((trianglePrice n+1)*B/d) (miss d f) := by
  have hu : Jet (Icc 0 1) (0+n+2) B f := by simpa using hf
  exact derivative_miss_triangle hd (show d+0=d by rfl) hn (by omega : 0+n≤n) hD hu



#print axioms miss_jet_triangle
end EHReflect.Grid
