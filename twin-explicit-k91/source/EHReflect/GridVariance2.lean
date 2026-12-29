import EHReflect.GridDeriv

/-! First and second moments for the Bernstein operator at a degree reduced by j derivatives. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Set Resolution

theorem affine (m : ℕ) (x a b : ℝ) :
    curve m (fun i : ℕ => a*i+b) x = a*m*x+b := by
  induction m generalizing b with
  | zero => simp [curve,poly]
  | succ m ih =>
    have ht : push (fun i : ℕ => a*i+b) 1 = fun i : ℕ => a*i+(b+a) := by
      funext i
      rw [push,Nat.cast_succ]
      ring
    rw [curve_succ,ht,ih,ih,Nat.cast_succ]
    ring

theorem quadratic (m : ℕ) (x a b : ℝ) :
    curve m (fun i : ℕ => (a*i+b)^2) x =
      (a*m*x+b)^2+a^2*m*x*(1-x) := by
  induction m generalizing b with
  | zero => simp [curve,poly]
  | succ m ih =>
    have ht : push (fun i : ℕ => (a*i+b)^2) 1 = fun i : ℕ => (a*i+(b+a))^2 := by
      funext i
      rw [push,Nat.cast_succ]
      ring
    rw [curve_succ,ht,ih,ih,Nat.cast_succ]
    ring

variable {d m j : ℕ} {x : ℝ}

def offset (d : ℕ) (x : ℝ) (i : ℕ) := (i:ℝ)/d-x

theorem offset_affine (d : ℕ) (x : ℝ) :
    offset d x = fun i : ℕ => (1/(d:ℝ))*i + (-x) := by
  funext i
  unfold offset
  ring

theorem shift_mean (hd : 0 < d) (hj : m+j=d) (x : ℝ) :
    curve m (offset d x) x = -(j:ℝ)*x/d := by
  have he : (m:ℝ)+j=d := by exact_mod_cast hj
  rw [offset_affine,affine]
  field_simp
  linarith only [congrArg (fun z => z*x) he]

theorem shift_second (hd : 0 < d) (hj : m+j=d) (h : j ≤ 8) (hx : x ∈ Icc (0:ℝ) 1) :
    curve m (fun i : ℕ => (offset d x i)^2) x ≤ 9/(d:ℝ) := by
  have h₁ := shift_mean hd hj x
  rw [offset_affine,affine] at h₁
  rw [offset_affine,quadratic,h₁]
  have h₂ : (j:ℝ) ≤ 8 := by exact_mod_cast h
  have hm : (m:ℝ)+j=d := by exact_mod_cast hj
  have h₃ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg j)
  have h₄ := pow_le_one₀ hx.1 hx.2 (n:=2)
  have h₅ := mul_le_one₀ hx.2 (sub_nonneg.mpr hx.2) (sub_le_self 1 hx.1)
  apply le_of_mul_le_mul_right _ (show 0 < (d:ℝ)^2 by positivity)
  field_simp
  rw [show (9:ℝ)*(d:ℝ)^2/d = 9*d by rw [div_eq_iff (by positivity)];ring]
  linarith only [hm,h₃,mul_le_mul_of_nonneg_left h₄ (sq_nonneg (j:ℝ)),
    mul_le_mul_of_nonneg_left h₅ (Nat.cast_nonneg m),Nat.cast_nonneg (α:=ℝ) m,Nat.cast_nonneg (α:=ℝ) j]

#print axioms affine
#print axioms quadratic
#print axioms offset_affine
#print axioms shift_mean
#print axioms shift_second
end EHReflect.Grid
