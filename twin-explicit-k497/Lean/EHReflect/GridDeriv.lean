import EHReflect.GridOperator

/-! Differentiate the Bernstein polynomial by taking a forward difference of its coefficient sequence. -/
noncomputable section
namespace EHReflect.Grid
open Finset Moments Set Resolution

def changeBy (m : ℕ) (F : ℕ → ℝ) (i : ℕ) :=
  m * (F (i+1)-F i)

theorem change_curve (m d : ℕ) (F : ℕ → ℝ) (x : ℝ) :
    curve d (changeBy m F) x =
      m*(curve d (push F 1) x - curve d F x) := by
  unfold changeBy
  rw [curve_scale,curve_sub]
  rfl

theorem curve_deriv (d : ℕ) (F : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (curve (d+1) F) (curve d (changeBy (d+1) F) x) x := by
  induction d generalizing F with
  | zero =>
    have h := ((((hasDerivAt_id' x).const_sub (1:ℝ)).mul_const (F 0)).add
      ((hasDerivAt_id' x).mul_const (F 1)))
    change HasDerivAt (fun y => (1-y)*F 0+y*F 1) (((↑(0+1:ℕ)):ℝ)*(F 1-F 0)) x
    convert h using 1
    norm_num
    ring
  | succ d ih =>
    have h := ((((hasDerivAt_id' x).const_sub (1:ℝ)).mul (ih F)).add
      ((hasDerivAt_id' x).mul (ih (push F 1))))
    convert h using 1
    rw [change_curve,change_curve,change_curve,curve_succ,curve_succ]
    push_cast
    ring

def sample (d : ℕ) (F : ℝ → ℝ) (j : ℕ) := F ((j:ℝ)/d)
def smooth (d : ℕ) (F : ℝ → ℝ) := curve d (sample d F)
def miss (d : ℕ) (F : ℝ → ℝ) (x : ℝ) := F x - smooth d F x

theorem sample_in {d i : ℕ} (hi : i ≤ d) (hd : 0 < d) :
    (i:ℝ)/d ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hi)⟩

theorem lipschitz {f : ℝ → ℝ} {B x y : ℝ}
    (hd : ∀ t, HasDerivAt f (deriv f t) t) (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv f t| ≤ B)
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |f y-f x| ≤ B*|y-x| := by
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (fun t _ => (hd t).differentiableAt)
      (fun t ht => by rw [Real.norm_eq_abs];exact hb t ht) hx hy

theorem sampled_diff {d : ℕ} {f : ℝ → ℝ} {B : ℝ} (hd : 0 < d)
    (hf : ∀ t, HasDerivAt f (deriv f t) t)
    (hb : ∀ t ∈ Icc (0:ℝ) 1, |deriv f t| ≤ B)
    (i : ℕ) (hi : i < d) : |changeBy d (sample d f) i| ≤ B := by
  have h := lipschitz hf hb (sample_in hi.le hd) (sample_in hi hd)
  rw [Nat.cast_succ,add_div,add_sub_cancel_left,abs_of_pos (show 0 < (1:ℝ)/d by positivity)] at h
  rw [changeBy,sample,sample,abs_mul,abs_of_pos (by positivity),Nat.cast_succ,add_div]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)).trans_eq (by field_simp)

#print axioms change_curve
#print axioms curve_deriv
#print axioms sample_in
#print axioms lipschitz
#print axioms sampled_diff
end EHReflect.Grid
