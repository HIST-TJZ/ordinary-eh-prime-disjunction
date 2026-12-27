import EHReflect.K497VecBound
import EHReflect.K497Transition39
noncomputable section
namespace EHReflect.Resolution.K497
open Grid Leibniz Set MeasureTheory
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 3000
theorem broad_rem_nat {j : ℕ} (hj : j≤1) :
    vecNat false 10 j*2^88≤2^(2+49*10) := by
  interval_cases j <;> decide +kernel
theorem reflect_rem_nat {j : ℕ} (hj : j≤1) :
    vecNat true 11 j*(4*2^50)≤3*2^(2+49*11) := by
  interval_cases j <;> decide +kernel
theorem broad_rem_pay {j : ℕ} (hj : j≤1) :
    vecV false 10 j≤Four.dy 88 := by
  unfold vecV Four.dy
  rw [div_pow,one_pow]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast broad_rem_nat hj
theorem reflect_rem_pay {j : ℕ} (hj : j≤1) :
    vecV true 11 j≤(3/4)*Four.dy 50 := by
  have h : vecV true 11 j≤3/(4*2^50) := by
    unfold vecV
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast reflect_rem_nat hj
  exact h.trans_eq (by norm_num [Four.dy])

theorem rem_jet_of {F : ℝ→ℝ} (hF : HasTower F) {d k : ℕ} {eps : ℝ}
    (hb : ∀ x∈Icc (0:ℝ) 1, |restN d k F x|≤eps)
    (hd : ∀ x∈Icc (0:ℝ) 1, |deriv (restN d k F) x|≤eps) :
    Jet (Icc 0 1) 1 eps (remN d k F) := by
  have hT := restN_tower hF d k
  have hc : Continuous (restN d k F) := towerCont hT 0
  have hc' : Continuous (deriv (restN d k F)) := towerCont hT 1
  have hcut : HasTower (fun x : ℝ=>Real.smoothTransition (2-x)) := by
    simpa only [neg_one_mul,neg_add_eq_sub] using Radius.affineCompTower smoothTower (-1) 2
  have hD (x : ℝ) : HasDerivAt (remN d k F) (deriv (restN d k F) x*Real.smoothTransition (2-x)+
      restN d k F x*deriv (fun y : ℝ=>Real.smoothTransition (2-y)) x) x := (hT 0 x).mul (hcut 0 x)
  have hDc : Continuous (fun x=>deriv (restN d k F) x*Real.smoothTransition (2-x)+
      restN d k F x*deriv (fun y : ℝ=>Real.smoothTransition (2-y)) x) :=
    (hc'.mul (towerCont hcut 0)).add (hc.mul (towerCont hcut 1))
  have hcutZero (x : ℝ) (hx : x∈Icc (0:ℝ) 1) : deriv (fun y : ℝ=>Real.smoothTransition (2-y)) x=0 := by
    have h := (smoothTower 0 (2-x)).comp x ((hasDerivAt_id' x).const_sub 2)
    rw [(show (Leibniz.D 1 Real.smoothTransition) (2-x)=0 from (Radius.flat_right _ (by linarith [hx.2])).1),zero_mul] at h
    exact h.deriv
  have hnn := (abs_nonneg _).trans (hb 0 (by norm_num))
  refine ⟨hnn,fun x hx=>?_,_,hD,⟨hnn,fun x hx=>?_,hDc⟩⟩
  · rw [remN,Real.smoothTransition.one_of_one_le (by linarith only [hx.2]),mul_one];exact hb x hx
  · dsimp;rw [Real.smoothTransition.one_of_one_le (by linarith only [hx.2]),mul_one,hcutZero x hx,mul_zero,add_zero];exact hd x hx

theorem broad_rem_closed : Jet (Icc 0 1) 1 (Four.dy 88) (remN D497 10 broad) := by
  apply rem_jet_of broadTower
  · intro x hx
    exact (rest_vec_bound transition39 false (k:=10) (j:=0) (by decide) hx).trans (broad_rem_pay (by decide))
  · intro x hx
    exact (rest_vec_bound transition39 false (k:=10) (j:=1) (by decide) hx).trans (broad_rem_pay (by decide))
theorem reflect_rem_closed : Jet (Icc 0 1) 1 ((3/4)*Four.dy 50) (remN D497 11 reflect) := by
  apply rem_jet_of reflectTower
  · intro x hx
    exact (rest_vec_bound transition39 true (k:=11) (j:=0) (by decide) hx).trans (reflect_rem_pay (by decide))
  · intro x hx
    exact (rest_vec_bound transition39 true (k:=11) (j:=1) (by decide) hx).trans (reflect_rem_pay (by decide))
#print axioms broad_rem_closed
#print axioms reflect_rem_closed
end EHReflect.Resolution.K497
