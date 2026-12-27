import EHReflect.RadiusSlope

/-! Increment bounds for the corrected Bernstein series. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset
open scoped ContDiff

open Moments Grid

variable {d i j : ℕ} {f : ℝ → ℝ} {B : ℝ}

theorem Bend.series (h : Bend f B) (hd : 2 ≤ d) (n : ℕ) (hi : j+i < d) :
    |changeBy d (coeffs d n f) (j+i) - changeBy d (coeffs d n f) j| ≤
      ((2:ℝ)^n-1)*B*(i/d) := by
  induction n generalizing f B with
  | zero => simp [coeffs,changeBy]
  | succ n ih =>
    have he (k : ℕ) : changeBy d (coeffs d (n+1) f) k =
        changeBy d (sample d f) k + changeBy d (coeffs d n (Grid.miss d f)) k := by
      simp only [changeBy,coeffs]
      ring
    rw [he,he,add_sub_add_comm]
    refine ((abs_add_le _ _).trans (add_le_add (h.gap (by omega : 0 < d) hi)
      (ih (h.miss hd)))).trans_eq ?_
    rw [pow_succ]
    ring

structure Bounds (d : ℕ) (F : ℕ → ℝ) : Prop where
  lip : ∀ j, j < d → |changeBy d F j| ≤ 128
  bend : ∀ i j, j+i < d →
    |changeBy d F (j+i) - changeBy d F j| ≤ (2:ℝ)^17*(i/d)

theorem corrected (hd : 2 ≤ d) (hl : Slope f 8) (hb : Bend f 8192) :
    Bounds d (coeffs d 4 f) := by
  refine ⟨fun j hj => (coeffs_lip (by omega : 0 < d) hl 4 j hj).trans (by norm_num),?_⟩
  intro i j hij
  exact (hb.series hd 4 hij).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem slope_cost {F : ℕ → ℝ} (h : Bounds d F) (hj : j+i < d) :
    |changeBy d F (j+i) - changeBy d F j| ≤ (2:ℝ)^8 :=
  (abs_sub _ _).trans ((add_le_add (h.lip _ hj) (h.lip _ (by omega))).trans_eq (by norm_num))

theorem change_step (d i j : ℕ) (F : ℕ → ℝ) :
    d * step (step F i) 1 j = changeBy d F (j+i) - changeBy d F j := by
  simp only [changeBy,step,add_assoc,add_comm i 1]
  ring

#print axioms Bend.series
#print axioms corrected
#print axioms slope_cost
#print axioms change_step

end EHReflect.Resolution.Radius
