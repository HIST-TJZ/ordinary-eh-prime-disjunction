import EHReflect.SizedGuard

/-! Uniform smoothness through order two costs a single reciprocal width. Higher derivative constants affect only the starting point. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Tower Four

theorem addCosts {n : ℕ} {B C : ℝ} {F G : ℝ → ℝ} (h : SmoothCost n B F)
    (h' : SmoothCost n C G) : SmoothCost n (B+C) (fun x => F x+G x) := by
  have he {x : ℝ} (hx : 0 ≤ x) := (abs_add_le _ _).trans
    (add_le_add (h.bound _ hx) (h'.bound _ hx))
  induction n generalizing F G with
  | zero => exact ⟨h.cont.add h'.cont,fun _ hx => he hx⟩
  | succ n ih =>
    exact ⟨fun _ hx => he hx,fun x => deriv F x + deriv G x,
      fun x => (h.d _).add (h'.d _),ih h.down h'.down
        (fun hx => (abs_add_le _ _).trans (add_le_add (h.down.bound _ hx) (h'.down.bound _ hx)))⟩

theorem twoOrders (j : ℕ) : SmoothCost 2 (productPrice 2 1 (transitionPrice 2 * ((Four.width j)⁻¹)^2)) (Four.approximant j) := by
  let η := Four.width j
  have hp : 0 < η := Four.width_pos j
  have he : η ≤ 1 := by linarith only [show η ≤ 1/16 from Four.width_le j]
  have ht : 1 ≤ η⁻¹ := (one_le_inv₀ hp).mpr he
  have hf : Jet (Icc 0 1) 2 1 (fun x => 1/2-x) := by
    have h := Jet.affine (c:=1/2) (Icc 0 1) 2 (by norm_num : |(-1:ℝ)| ≤ 1)
      (fun x hx => abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)
    simpa only [neg_one_mul,neg_add_eq_sub] using h
  have hg := (transition 2).affine_global ht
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

def secondPrice (n : ℕ) := (2:ℝ)^(60+n)

theorem rise (n : ℕ) : gainPrice/Four.width n ≤ secondPrice n := by
  exact (upM.div (downWidth n)).le (down2Pow (60+n)) (by omega)

theorem increment (n : ℕ) :
    SmoothCost 2 (secondPrice n) (fun t => approximant (n+1) t - approximant n t) := by
  have hp := Four.width_pos n
  have h₁ : Four.width n ≤ 1 := (Four.width_le n).trans (by norm_num)
  have hm := gain_numeric.1
  have hv := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right hm h₁)
  have hb := gain_numeric.2
  have hc := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp gain_smooth).2).2.continuous
  refine ⟨?_,slopeBump (Four.width n),step_deriv n,?_,_,slope_deriv (Four.width n),?_,?_⟩
  · intro x _
    change |approximant (n+1) x - approximant n x| ≤ secondPrice n
    rw [approximant_diff,abs_mul,abs_of_pos hp]
    exact (mul_le_of_le_one_left (abs_nonneg _) h₁).trans
      ((hb _).1.trans (hv.trans (rise n)))
  · intro x _
    rw [slopeBump,abs_neg]
    exact (hb _).2.1.trans (hv.trans (rise n))
  · exact (hc.comp (continuous_iff_continuousAt.mpr fun x =>
      (loc_deriv (Four.width n) x).continuousAt)).div_const _
  · intro x _
    rw [abs_div,abs_of_pos hp]
    exact (div_le_div_of_nonneg_right (hb _).2.2 hp.le).trans (rise n)

theorem approxTwo (j : ℕ) : SmoothCost 2 (secondPrice j) (approximant j) := by
  induction j with
  | zero =>
    have h := (upOne (le_refl (2:ℝ))).product 2 (upT2.mul ((downWidth 0).inv.pow 2))
    exact (twoOrders 0).mono (h.le (down2Pow (60+0)) (by norm_num))
  | succ j ih =>
    have h := addCosts ih (increment j)
    have h₁ : secondPrice j + secondPrice j = secondPrice (j+1) := by
      rw [secondPrice,secondPrice,← Nat.add_assoc,pow_succ,mul_two]
    simpa only [h₁,add_sub_cancel] using h

#print axioms twoOrders
#print axioms increment
#print axioms approxTwo

end EHReflect.Resolution.SizedLimit
