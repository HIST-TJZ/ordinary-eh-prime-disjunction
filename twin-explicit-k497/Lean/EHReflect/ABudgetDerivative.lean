import EHReflect.ABudgetAtomPoly
import EHReflect.ABudgetModular
import EHReflect.QuantTransition
noncomputable section
namespace EHReflect.Resolution.ABudget
open Filter Topology Set Leibniz
open Interval

def localDen (x : ℝ) := expNegInvGlue x + expNegInvGlue (1-x)
theorem localDenPos (x : ℝ) : 0 < localDen x := Real.smoothTransition.pos_denom x
theorem localDenJet (n : ℕ) : Jet univ n (atomPrice n 0+atomPrice n 0) localDen := by
  have hf := glue_jet n
  have hg : Jet univ n (atomPrice n 0) (fun x => expNegInvGlue (1-x)) := by
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using
      hf.affine_global (le_refl 1) (by norm_num : |(-1:ℝ)| ≤ 1) 1 univ
  exact hf.add hg
theorem localSmoothTower : HasTower Real.smoothTransition := tower fun i => ⟨_,transition i⟩

theorem atomPoly_form (k : ℕ) (hk : k ≤ 5) (x : ℝ) (hx : 0 < x) :
    atomPoly k x = atomForm k x⁻¹ := by
  interval_cases k <;>
    simp [atomPoly,atomForm,coeffs,horner,atom,expNegInvGlue,not_le.mpr hx] <;> ring

theorem atomPoly_nonpos (k : ℕ) (hk : k ≤ 5) (x : ℝ) (hx : x ≤ 0) :
    atomPoly k x = 0 := by
  interval_cases k <;> simp [atomPoly,atom,expNegInvGlue.zero_of_nonpos hx]

def denPoly (n : ℕ) (x : ℝ) := atomPoly n x + (-1:ℝ)^n * atomPoly n (1-x)

theorem denPoly_step (n : ℕ) (hn : n < 5) (x : ℝ) :
    HasDerivAt (denPoly n) (denPoly (n+1) x) x := by
  have h := (atomPoly_step n hn (1-x)).comp x
    ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x))
  have hh := (atomPoly_step n hn x).add (h.const_mul ((-1:ℝ)^n))
  convert hh using 1; simp [denPoly,pow_succ,Function.comp_def]

theorem denPoly_eq (n : ℕ) (hn : n ≤ 5) : D n localDen = denPoly n := by
  induction n with
  | zero =>
    funext x
    simp [D,localDen,denPoly,atomPoly,atom_zero]
  | succ n ih =>
    rw [D,ih (by omega)]
    funext x
    exact (denPoly_step n (by omega) x).deriv

theorem denPoly_parity (n : ℕ) (hn : n ≤ 5) (x : ℝ) :
    denPoly n x = Interval.den (fun k => atomPoly k x) (fun k => atomPoly k (1-x)) n := by
  interval_cases n <;> norm_num [denPoly,Interval.den]

theorem denPoly_value (n : ℕ) (hn : n ≤ 5) (x : ℝ) :
    D n localDen x = Interval.den (fun k => atomPoly k x) (fun k => atomPoly k (1-x)) n := by
  rw [denPoly_eq n hn]
  exact denPoly_parity n hn x

theorem transition_product : (fun x => localDen x*Real.smoothTransition x) = expNegInvGlue := by
  funext x
  rw [mul_comm]
  exact div_mul_cancel₀ _ (localDenPos x).ne'

/-- Explicit recurrence using only the existing product-tower identity. -/
theorem transition_qForm (n : ℕ) (hn : n ≤ 5) (x : ℝ) :
    D n Real.smoothTransition x =
      Interval.qForm n (fun k => atomPoly k x) (fun k => atomPoly k (1-x)) := by
  let a := fun k => atomPoly k x
  let b := fun k => atomPoly k (1-x)
  let d := Interval.den a b
  have hd : d 0 = localDen x := (denPoly_value 0 (by decide) x).symm
  have hdn : d 0 ≠ 0 := by rw [hd]; exact (localDenPos x).ne'
  have hden (i : ℕ) (hi : i ≤ 5) : D i localDen x = d i := denPoly_value i hi x
  have hatom (i : ℕ) (hi : i ≤ 5) : D i expNegInvGlue x = a i := congrFun (atomPoly_eq i hi) x
  have hprod (i : ℕ) := leadingD (tower fun k => ⟨_,localDenJet k⟩) localSmoothTower i x
  have h0 : D 0 Real.smoothTransition x = q0 a b := by
    have h := hprod 0
    rw [transition_product,hatom 0 (by decide),← hd] at h
    simp only [tail,add_zero] at h
    unfold q0 qNext
    simp only [List.foldl_nil,Rat.cast_zero,neg_zero,add_zero]
    change _ = a 0 * (d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  have h1 : D 1 Real.smoothTransition x = q1 a b := by
    have h := hprod 1
    rw [transition_product,hatom 1 (by decide),← hd] at h
    simp only [tail,row,Leibniz.sequence,zero_add,add_zero,Nat.reduceAdd] at h
    rw [hden 1 (by decide),h0] at h
    unfold q1 qNext
    simp only [List.foldl_cons,List.foldl_nil,Rat.cast_zero,Rat.cast_one,zero_add,mul_one]
    change _ = (a 1 + -(d 1 * q0 a b))*(d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  have h2 : D 2 Real.smoothTransition x = q2 a b := by
    have h := hprod 2
    rw [transition_product,hatom 2 (by decide),← hd] at h
    simp only [tail,row,Leibniz.sequence,zero_add,add_zero,Nat.reduceAdd] at h
    rw [hden 1 (by decide),hden 2 (by decide),h0,h1] at h
    unfold q2 qNext
    simp only [List.foldl_cons,List.foldl_nil,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,zero_add,mul_one]
    change _ = (a 2 + -(d 1 * 2 * q1 a b + d 2 * q0 a b))*(d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  have h3 : D 3 Real.smoothTransition x = q3 a b := by
    have h := hprod 3
    rw [transition_product,hatom 3 (by decide),← hd] at h
    simp only [tail,row,Leibniz.sequence,zero_add,add_zero,Nat.reduceAdd] at h
    rw [hden 1 (by decide),hden 2 (by decide),hden 3 (by decide),h0,h1,h2] at h
    unfold q3 qNext
    simp only [List.foldl_cons,List.foldl_nil,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,zero_add,mul_one]
    change _ = (a 3 + -(d 1 * 3 * q2 a b + d 2 * 3 * q1 a b + d 3 * q0 a b))*(d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  have h4 : D 4 Real.smoothTransition x = q4 a b := by
    have h := hprod 4
    rw [transition_product,hatom 4 (by decide),← hd] at h
    simp only [tail,row,Leibniz.sequence,zero_add,add_zero,Nat.reduceAdd] at h
    rw [hden 1 (by decide),hden 2 (by decide),hden 3 (by decide),hden 4 (by decide),h0,h1,h2,h3] at h
    unfold q4 qNext
    simp only [List.foldl_cons,List.foldl_nil,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,zero_add,mul_one]
    change _ = (a 4 + -(d 1 * 4 * q3 a b + d 2 * 6 * q2 a b + d 3 * 4 * q1 a b + d 4 * q0 a b))*(d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  have h5 : D 5 Real.smoothTransition x = q5 a b := by
    have h := hprod 5
    rw [transition_product,hatom 5 (by decide),← hd] at h
    simp only [tail,row,Leibniz.sequence,zero_add,add_zero,Nat.reduceAdd] at h
    rw [hden 1 (by decide),hden 2 (by decide),hden 3 (by decide),hden 4 (by decide),hden 5 (by decide),h0,h1,h2,h3,h4] at h
    unfold q5 qNext
    simp only [List.foldl_cons,List.foldl_nil,Rat.cast_zero,Rat.cast_one,Rat.cast_ofNat,zero_add,mul_one]
    change _ = (a 5 + -(d 1 * 5 * q4 a b + d 2 * 10 * q3 a b + d 3 * 10 * q2 a b + d 4 * 5 * q1 a b + d 5 * q0 a b))*(d 0)⁻¹
    rw [← div_eq_mul_inv]
    apply (eq_div_iff hdn).mpr
    linarith only [h]
  interval_cases n
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

#print axioms atomPoly_form
#print axioms denPoly_eq
#print axioms transition_qForm
end EHReflect.Resolution.ABudget
