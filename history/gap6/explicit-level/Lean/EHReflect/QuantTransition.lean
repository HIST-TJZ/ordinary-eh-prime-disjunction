import EHReflect.QuantJetRules
import EHReflect.QuantGlue
import EHReflect.PowerProfile

/-! Numerical majorants for the standard smooth transition and its use
in the forward sieve, reverse powers, and reflected half profiles. -/
noncomputable section
namespace EHReflect.Resolution
open Set Arithmetic Limit

def transitionPrice (n : ℕ) :=
  productPrice n (atomPrice n 0) (inversePrice (atomPrice n 0+atomPrice n 0) 9 n)

theorem transition (n : ℕ) : Jet univ n (transitionPrice n) Real.smoothTransition := by
  have hf := glue_jet n
  have hg : Jet univ n (atomPrice n 0) (fun x => expNegInvGlue (1-x)) := by
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using
      hf.affine_global (le_refl 1) (by norm_num : |(-1:ℝ)| ≤ 1) 1 univ
  have hh := (hf.add hg).inverse (by norm_num : (0:ℝ) ≤ 9)
    (fun x => (Real.smoothTransition.pos_denom x).ne') (fun x _ => glue_denom x)
  simpa only [Real.smoothTransition,div_eq_mul_inv] using hf.mul hh

theorem base_numeric (n : ℕ) : SmoothCost n (transitionPrice n) baseSieve := by
  have h : Jet (Icc 0 1) n (transitionPrice n) baseSieve := by
    have hx := (transition n).affine_global (le_refl 1) (by norm_num : |(-1:ℝ)| ≤ 1)
      1 (Icc 0 1)
    rw [show baseSieve = (fun x => Real.smoothTransition (1-x)) from rfl]
    simpa only [one_pow,mul_one,neg_one_mul,neg_add_eq_sub] using hx
  exact h.smooth (fun x hx => Short.base_ends x hx.le)

def reversePrice (j : ℕ) :=
  productPrice 6 (powerPrice 6 2 j) (transitionPrice 6*4^6)

theorem reverse_numeric (j : ℕ) : SmoothCost 6 (reversePrice j) (reversePower j) := by
  have hf : Jet (Icc 0 1) 6 2 (fun x => 2*x) := by
    have h := Jet.affine (c:=0) (Icc 0 1) 6 (by norm_num : |(2:ℝ)| ≤ 2)
      (fun x hx => by rw [add_zero,abs_of_nonneg (mul_nonneg (by norm_num) hx.1)]; linarith [hx.2])
    simpa only [add_zero] using h
  have hg : Jet (Icc 0 1) 6 (transitionPrice 6*4^6) (fun x => clipTail (2*x)) := by
    have h := (transition 6).affine_global (by norm_num : (1:ℝ) ≤ 4)
      (by norm_num : |(-4:ℝ)| ≤ 4) 3 (Icc 0 1)
    rw [show (fun x => clipTail (2*x)) = (fun x => Real.smoothTransition (-4*x+3))
      from funext fun x => congrArg Real.smoothTransition (by ring : 3-2*(2*x) = -4*x+3)]
    exact h
  exact ((hf.pow j).mul hg).smooth (fun x hx => reverse_zero j x (by linarith))

def approxPrice (j : ℕ) :=
  productPrice 6 1 (transitionPrice 6 * ((Four.width j)⁻¹)^6)

theorem profile_numeric (j : ℕ) : SmoothCost 6 (approxPrice j) (Four.approximant j) := by
  let η := Four.width j
  have hp : 0 < η := Four.width_pos j
  have he : η ≤ 1 := by linarith only [show η ≤ 1/16 from Four.width_le j]
  have ht : 1 ≤ η⁻¹ := (one_le_inv₀ hp).mpr he
  have hf : Jet (Icc 0 1) 6 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 6 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  have hg := (transition 6).affine_global ht
    (show |-(η⁻¹)| ≤ η⁻¹ by rw [abs_neg,abs_of_pos (inv_pos.mpr hp)])
      (1/2/η-1/2) (Icc 0 1)
  have hh : Four.approximant j =
      (fun x => (1/2-x)*Real.smoothTransition (-(η⁻¹)*x+(1/2/η-1/2))) := by
    funext x
    change η * (((1/2-x)/η) * Real.smoothTransition ((1/2-x)/η - 1/2)) = _
    rw [← mul_assoc,mul_div_cancel₀ _ hp.ne']
    congr 2
    ring
  have hz : ∀ x : ℝ, 1 < x → Four.approximant j x = 0 :=
    fun _ hx => Four.profile_zero hp (by linarith)
  apply Jet.smooth _ hz
  rw [hh]
  exact hf.mul hg

#print axioms transition
#print axioms base_numeric
#print axioms reverse_numeric
#print axioms profile_numeric
end EHReflect.Resolution
