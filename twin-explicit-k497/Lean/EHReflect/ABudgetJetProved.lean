import EHReflect.ABudgetDerivative
import EHReflect.ABudgetCover
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology Set Leibniz
open Interval

theorem transition_sym (x : ℝ) : Real.smoothTransition x + Real.smoothTransition (1-x) = 1 := by
  unfold Real.smoothTransition
  rw [sub_sub_cancel]
  have hp := localDenPos x
  unfold localDen at hp
  rw [add_comm (expNegInvGlue (1-x)) (expNegInvGlue x),← add_div]
  exact div_self hp.ne'

theorem transition_reflected (n : ℕ) (x : ℝ) :
    D (n+1) Real.smoothTransition x =
      (-1:ℝ)^n * D (n+1) Real.smoothTransition (1-x) := by
  induction n generalizing x with
  | zero =>
    have hfun : (fun y => Real.smoothTransition y + Real.smoothTransition (1-y)) = fun _ : ℝ => 1 :=
      funext transition_sym
    have hc := (localSmoothTower 0 (1-x)).comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
    have hh := (localSmoothTower 0 x).add hc
    change HasDerivAt (fun y => Real.smoothTransition y + Real.smoothTransition (1-y)) _ x at hh
    rw [hfun] at hh
    have hu := hh.unique (hasDerivAt_const x (1:ℝ))
    norm_num at hu ⊢
    linarith only [hu]
  | succ n ih =>
    have hfun : D (n+1) Real.smoothTransition =
        fun y => (-1:ℝ)^n*D (n+1) Real.smoothTransition (1-y) := funext ih
    have hc := (localSmoothTower (n+1) (1-x)).comp x
      ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
    have hh := hc.const_mul ((-1:ℝ)^n)
    have h0 := localSmoothTower (n+1) x
    rw [hfun] at h0
    have hu := h0.unique hh
    rw [pow_succ]
    simp at hu
    linarith only [hu]

theorem leftDerivative (k : ℕ) (hk : k ≤ 5) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1/2) :
    |D k Real.smoothTransition x| ≤ 2^20 := by
  rw [transition_qForm k hk x]
  have hleft (j : ℕ) (hj : j ≤ 5) : atomPoly j x = leftAtom j x := by
    by_cases hz : x = 0
    · rw [leftAtom,if_pos hz]
      exact atomPoly_nonpos j hj x (by linarith)
    · rw [leftAtom,if_neg hz]
      exact atomPoly_form j hj x (lt_of_le_of_ne hx0 (Ne.symm hz))
  have hright (j : ℕ) (hj : j ≤ 5) : atomPoly j (1-x) = atomForm j (1-x)⁻¹ :=
    atomPoly_form j hj _ (by linarith)
  have hh := leftCover x hx0 hx1 k hk
  -- qForm only uses derivatives through the chosen finite order.
  interval_cases k <;> simp only [qForm,q0,q1,q2,q3,q4,q5,qNext,Interval.den] at hh ⊢ <;>
    simpa only [hleft 0 (by decide),hleft 1 (by decide),hleft 2 (by decide),
      hleft 3 (by decide),hleft 4 (by decide),hleft 5 (by decide),
      hright 0 (by decide),hright 1 (by decide),hright 2 (by decide),
      hright 3 (by decide),hright 4 (by decide),hright 5 (by decide)] using hh

theorem allDerivative (k : ℕ) (hk : k ≤ 5) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    |D k Real.smoothTransition x| ≤ 2^20 := by
  by_cases h : x ≤ 1/2
  · exact leftDerivative k hk x hx.1 h
  cases k with
  | zero =>
    change |Real.smoothTransition x| ≤ 2^20
    rw [abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact (Real.smoothTransition.le_one x).trans (by norm_num)
  | succ n =>
    rw [transition_reflected n x,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact leftDerivative (n+1) hk (1-x) (by linarith only [hx.2])
      (by linarith only [le_of_not_ge h])

theorem jetGateProved : Jet (Icc (0:ℝ) 1) 5 (2^20) Real.smoothTransition := by
  have hb : 0 ≤ (2:ℝ)^20 := by positivity
  have H (i j : ℕ) (hij : i+j ≤ 5) : Jet (Icc (0:ℝ) 1) j (2^20) (D i Real.smoothTransition) := by
    induction j generalizing i with
    | zero => exact ⟨hb,fun x hx => allDerivative i (by omega) x hx,continuousD localSmoothTower i⟩
    | succ j ih =>
      exact ⟨hb,fun x hx => allDerivative i (by omega) x hx,_,localSmoothTower i,ih (i+1) (by omega)⟩
  exact H 0 5 (by decide)

#print axioms transition_reflected
#print axioms allDerivative
#print axioms jetGateProved
end EHReflect.Resolution.ABudget
