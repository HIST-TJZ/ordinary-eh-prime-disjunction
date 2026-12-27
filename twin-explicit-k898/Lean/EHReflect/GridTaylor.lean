import EHReflect.GridVariance2

/-! A quadratic Taylor bound and a uniform value estimate for perturbed Bernstein data. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Set Resolution

variable {B : ℝ} {f : ℝ → ℝ} {x y : ℝ}

theorem slope_between {g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t) (hxy : x < y) :
    ∃ z ∈ Ioo x y, f y - f x = g z * (y-x) := by
  have hc := continuous_iff_continuousAt.mpr (fun t => (hd t).continuousAt)
  obtain ⟨z,hz,hu⟩ := exists_hasDerivAt_eq_slope f g hxy hc.continuousOn (fun t _ => hd t)
  exact ⟨z,hz,((eq_div_iff (sub_pos.mpr hxy).ne').mp hu).symm⟩

theorem slope_closed {g : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (g t) t)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ Icc (0:ℝ) 1, |z-x| ≤ |y-x| ∧ f y - f x = g z * (y-x) := by
  rcases lt_trichotomy x y with h|h|h
  · obtain ⟨z,hz,he⟩ := slope_between hd h
    exact ⟨z,⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩,
      by rw [abs_of_pos (sub_pos.mpr hz.1),abs_of_pos (sub_pos.mpr h)]
         linarith only [hz.2],he⟩
  · subst y
    exact ⟨x,hx,le_rfl,by simp⟩
  · obtain ⟨z,hz,he⟩ := slope_between hd h
    refine ⟨z,⟨hy.1.trans hz.1.le,hz.2.le.trans hx.2⟩,?_,?_⟩
    · rw [abs_of_neg (sub_neg.mpr hz.2),abs_of_neg (sub_neg.mpr h)]
      linarith only [hz.1]
    · linarith only [he]

theorem taylor (hf : Jet (Icc 0 1) 2 B f) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f y-(f x+deriv f x*(y-x))| ≤ B*(y-x)^2 := by
  obtain ⟨z,hz,hd,he⟩ := slope_closed hf.next.1 hx hy
  have hl := (lipschitz hf.next.2.next.1 hf.next.2.next.2.bound hx hz).trans
    (mul_le_mul_of_nonneg_left hd hf.nn)
  rw [show f y-(f x+deriv f x*(y-x))=(deriv f z-deriv f x)*(y-x) by linarith only [he],
    abs_mul,← sq_abs (y-x),pow_two,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hl (abs_nonneg _)

theorem curve_dom {m : ℕ} {F T H : ℕ → ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hb : ∀ i ≤ m, |F i-T i| ≤ H i) :
    |curve m F x-curve m T x| ≤ curve m H x := by
  have hl := curve_mono (d:=m) (F:=fun i => T i-F i) (G:=H) hx (fun i hi => by
    change T i-F i ≤ H i
    rw [← neg_sub]
    exact (neg_le_abs _).trans (hb i hi))
  have hu := curve_mono (d:=m) (F:=fun i => F i-T i) (G:=H) hx
    (fun i hi => (le_abs_self _).trans (hb i hi))
  rw [curve_sub] at hl hu
  rw [abs_le]
  constructor <;> linarith only [hl,hu]

#print axioms slope_between
#print axioms slope_closed
#print axioms taylor
#print axioms curve_dom
end EHReflect.Grid
