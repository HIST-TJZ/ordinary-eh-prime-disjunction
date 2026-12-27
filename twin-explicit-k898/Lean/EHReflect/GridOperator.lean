import EHReflect.GridRank

/-! Positivity, linearity and preservation of constants by the Bernstein operator. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Set Resolution

variable {F G : ℕ → ℝ} {x : ℝ} {d : ℕ}

theorem curve_succ (d : ℕ) (F : ℕ → ℝ) (x : ℝ) :
    curve (d+1) F x = (1-x)*curve d F x+x*curve d (push F 1) x := by rfl

theorem curve_cont (d : ℕ) (F : ℕ → ℝ) : Continuous (curve d F) := by
  induction d generalizing F with
  | zero => exact continuous_const
  | succ d ih =>
    exact ((continuous_const.sub continuous_id).mul (ih F)).add (continuous_id.mul (ih _))

theorem curve_const (d : ℕ) (a x : ℝ) : curve d (fun _ => a) x = a := by
  rw [curve,poly_const,add_sub_cancel,one_pow,one_mul]

theorem curve_sub (d : ℕ) (F G : ℕ → ℝ) (x : ℝ) :
    curve d (fun j => F j - G j) x = curve d F x - curve d G x :=
  poly_sub _ _ _ _ _

theorem curve_add (d : ℕ) (F G : ℕ → ℝ) (x : ℝ) :
    curve d (fun j => F j + G j) x = curve d F x + curve d G x := by
  have he := curve_sub d (fun j => F j + G j) G x
  simp only [add_sub_cancel_right] at he
  linarith only [he]

theorem curve_scale (d : ℕ) (a : ℝ) (F : ℕ → ℝ) (x : ℝ) :
    curve d (fun j => a * F j) x = a * curve d F x := by
  induction d generalizing F with
  | zero => rfl
  | succ d ih =>
    rw [curve_succ,curve_succ,
      show push (fun j => a * F j) 1 = (fun j => a * push F 1 j) by rfl,ih,ih]
    ring

theorem curve_mono (hx : x ∈ Icc (0:ℝ) 1) (h : ∀ i ≤ d, F i ≤ G i) :
    curve d F x ≤ curve d G x := by
  induction d generalizing F G with
  | zero => exact h 0 le_rfl
  | succ d ih =>
    rw [curve_succ,curve_succ]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih (fun i hi => h i (by omega)))
      (sub_nonneg.mpr hx.2)) (mul_le_mul_of_nonneg_left (ih (fun i hi => h (i+1) (by omega))) hx.1)

theorem curve_abs {A : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (h : ∀ i ≤ d, |F i| ≤ A) :
    |curve d F x| ≤ A := by
  have h₁ := curve_mono (F:=fun _ => -A) (G:=F) (d:=d) hx (fun i hi => (abs_le.mp (h i hi)).1)
  have h₂ := curve_mono (F:=F) (G:=fun _ => A) (d:=d) hx (fun i hi => (abs_le.mp (h i hi)).2)
  rw [curve_const] at h₁ h₂
  exact abs_le.mpr ⟨h₁,h₂⟩

#print axioms curve_succ
#print axioms curve_cont
#print axioms curve_const
#print axioms curve_sub
#print axioms curve_add
#print axioms curve_scale
#print axioms curve_mono
#print axioms curve_abs
end EHReflect.Grid
