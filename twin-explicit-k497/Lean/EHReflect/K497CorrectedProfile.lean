import EHReflect.K497ResidualClosed
import EHReflect.K497BoundaryClosed
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set Finset MeasureTheory
set_option maxHeartbeats 2000000
def corrFn (d : ℕ) : ℕ→(ℝ→ℝ)→ℝ→ℝ
| 0,_ => fun _=>0
| k+1,F => fun x=>F x+corrFn d k (miss d F) x

theorem corrSample (d k : ℕ) (F : ℝ→ℝ) : sample d (corrFn d k F)=coeffs d k F := by
  induction k generalizing F with
  | zero => rfl
  | succ k ih =>
    funext i
    have h := congrFun (ih (miss d F)) i
    exact congrArg (fun z=>sample d F i+z) h

theorem zeroTower : HasTower (fun _ : ℝ=>(0:ℝ)) := by
  have he (n : ℕ) : D n (fun _ : ℝ=>(0:ℝ))=fun _=>0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [D,ih];exact funext fun _=>deriv_const _ _
  intro n x
  rw [he,he]
  exact hasDerivAt_const x 0
theorem corrTower {F : ℝ→ℝ} (hF : HasTower F) (d k : ℕ) : HasTower (corrFn d k F) := by
  induction k generalizing F with
  | zero => exact zeroTower
  | succ k ih => exact addTower hF (ih (miss_tower hF d))

theorem corrD {F : ℝ→ℝ} (hF : HasTower F) (d k j : ℕ) (x : ℝ) :
    D j (corrFn d k F) x=∑ i∈range k,D j (restN d i F) x := by
  induction k generalizing F with
  | zero =>
    have he (j : ℕ) : D j (fun _ : ℝ=>(0:ℝ))=fun _=>0 := by
      induction j with
      | zero => rfl
      | succ j ih => rw [D,ih];exact funext fun _=>deriv_const _ _
    rw [corrFn,he,sum_range_zero]
  | succ k ih =>
    rw [corrFn,tower_add_D hF (corrTower (miss_tower hF d) d k),sum_range_succ']
    dsimp
    rw [ih (miss_tower hF d)]
    simp only [restN]
    ring
theorem corrD2_error (s : Bool) {k : ℕ} (hk : k≤11) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D 2 (corrFn D497 (k+1) (baseF s)) x-D 2 (baseF s) x|≤∑ i∈range k,vecV s (i+1) 2 := by
  rw [corrD (baseTower s),sum_range_succ',show restN D497 0 (baseF s)=baseF s from rfl,add_sub_cancel_right]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i hi=>rest_vec_bound transition39 s
    (by have := mem_range.mp hi;omega) hx))

theorem corrD_pair_error (s : Bool) {k : ℕ} (hk : k≤11) {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    |D 2 (corrFn D497 (k+1) (baseF s)) x-D 2 (baseF s) x|≤∑ i∈range k,vecV s (i+1) 2 :=
  corrD2_error s hk hx
#print axioms corrD2_error
end EHReflect.Resolution.K497
