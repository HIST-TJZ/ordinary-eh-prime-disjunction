import EHReflect.K497CascadeMid
noncomputable section
namespace EHReflect.Resolution.K497
open Leibniz Grid Set MeasureTheory
open scoped ContDiff
set_option maxHeartbeats 2000000
theorem smooth_tower_of {F : ℝ→ℝ} (hF : ContDiff ℝ ∞ F) : HasTower F := by
  intro n x
  induction n generalizing F with
  | zero => exact (hF.differentiable (by norm_num) x).hasDerivAt
  | succ n ih =>
    rw [←Dnext,←Dnext]
    exact ih (contDiff_infty_iff_deriv.mp hF).2

theorem curve_smooth (d : ℕ) (F : ℕ→ℝ) : ContDiff ℝ ∞ (curve d F) := by
  induction d generalizing F with
  | zero => exact contDiff_const
  | succ d ih =>
    have he : curve (d+1) F=fun x=>(1-x)*curve d F x+x*curve d (push F 1) x := rfl
    rw [he]
    exact ((contDiff_const.sub contDiff_id).mul (ih F)).add (contDiff_id.mul (ih _))

theorem miss_tower {F : ℝ→ℝ} (hF : HasTower F) (d : ℕ) : HasTower (miss d F) := by
  have hS := smooth_tower_of (curve_smooth d (sample d F))
  change HasTower (smooth d F) at hS
  have he : miss d F=fun x=>F x+(-1:ℝ)*smooth d F x := by funext x;unfold miss;ring
  rw [he]
  exact addTower hF (Radius.scaleLeftTower hS _)

theorem exact_smoothD {d j : ℕ} (hj : j≤d) (F : ℝ→ℝ) :
    D j (smooth d F)=curve (d-j) (sample d (cascade d j F)) := by
  induction j with
  | zero => simp [D,smooth,cascade]
  | succ j ih =>
    rw [D,ih (by omega),show d-j=(d-(j+1))+1 by omega]
    funext x
    rw [(curve_deriv _ _ x).deriv,←cascade_next (by omega : d-(j+1)+1+j=d)]

theorem exact_missD {d j : ℕ} (hj : j≤d) {F : ℝ→ℝ} (hF : HasTower F) (x : ℝ) :
    D j (miss d F) x=D j F x-curve (d-j) (sample d (cascade d j F)) x := by
  have hS := smooth_tower_of (curve_smooth d (sample d F))
  change HasTower (smooth d F) at hS
  have he : miss d F=fun x=>F x+(-1:ℝ)*smooth d F x := by funext x;unfold miss;ring
  rw [he,tower_add_D hF (Radius.scaleLeftTower hS _),Radius.D_scaleLeft hS,exact_smoothD hj]
  simp
  ring
#print axioms exact_missD
end EHReflect.Resolution.K497
