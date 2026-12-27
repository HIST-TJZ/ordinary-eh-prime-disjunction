import EHReflect.K497RootCover
noncomputable section
namespace EHReflect.Resolution.K497
open Polynomial Set Filter Topology Real
set_option maxHeartbeats 2000000
def atomPoly : ℕ → ℝ[X]
| 0 => 1
| n+1 => X^2 * (atomPoly n - derivative (atomPoly n))
theorem atomJet (n : ℕ) (x : ℝ) :
    Leibniz.D n expNegInvGlue x = (atomPoly n).eval x⁻¹ * expNegInvGlue x := by
  induction n generalizing x with
  | zero => simp [Leibniz.D,atomPoly]
  | succ n ih =>
    change deriv (Leibniz.D n expNegInvGlue) x = _
    rw [show Leibniz.D n expNegInvGlue = _ from funext ih]
    exact (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul (atomPoly n) x).deriv
theorem exp_poly_critical_bound {p : ℝ[X]} {C : ℝ} (hC : 0<C) (h0 : p.eval 0=0)
    (hc : ∀ x>0,(p.derivative-p).eval x=0 → |p.eval x/Real.exp x|≤C)
    {x : ℝ} (hx : 0≤x) : |p.eval x/Real.exp x|≤C := by
  by_contra! hbad
  let f : ℝ→ℝ := fun t => (p.eval t/Real.exp t)^2
  have hf : Continuous f := (p.continuous.div Real.continuous_exp (fun y => (Real.exp_pos y).ne')).pow 2
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa [f] using p.tendsto_div_exp_atTop.pow 2
  have he : ∀ᶠ y in atTop, f y<C^2 := ht.eventually (gt_mem_nhds (by positivity))
  obtain ⟨b,hb⟩ := eventually_atTop.mp he
  let B := max (x+1) b
  have hB : x<B := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hBe : f B<C^2 := hb B (le_max_right _ _)
  have hx' : x ∈ Icc (0:ℝ) B := ⟨hx,hB.le⟩
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨x,hx'⟩ hf.continuousOn
  have hfx : C^2<f x := by
    dsimp [f]
    rw [← sq_abs (p.eval x/Real.exp x)]
    exact pow_lt_pow_left₀ hbad hC.le (by decide)
  have hfz := hfx.trans_le (hm hx')
  have hz0 : 0<z := lt_of_le_of_ne hz.1 (by
    intro e
    rw [← e] at hfz
    simp [f,h0] at hfz
    exact (not_lt_of_ge (sq_nonneg C)) hfz)
  have hzB : z<B := lt_of_le_of_ne hz.2 (by
    intro e
    rw [e] at hfz
    exact (not_lt_of_ge hBe.le) hfz)
  have hd := (hm.isLocalMax (Icc_mem_nhds hz0 hzB)).deriv_eq_zero
  have hder := ((p.hasDerivAt z).div (Real.hasDerivAt_exp z) (Real.exp_pos z).ne').pow 2
  rw [hder.deriv] at hd
  have hzval : p.eval z≠0 := by
    intro e
    simp [f,e] at hfz
    exact (not_lt_of_ge (sq_nonneg C)) hfz
  have hn : (p.derivative-p).eval z=0 := by
    rw [Polynomial.eval_sub]
    rcases mul_eq_zero.mp hd with h|h
    · exact False.elim (by simp [hzval,(Real.exp_pos z).ne'] at h)
    · have h' := h
      field_simp [(Real.exp_pos z).ne'] at h'
      nlinarith only [h',Real.exp_pos z]
  have hgood := hc z hz0 hn
  have hle : f z≤C^2 := by
    dsimp [f]
    rw [← sq_abs (p.eval z/Real.exp z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hgood 2
  exact (not_lt_of_ge hle) hfz
#print axioms atomJet
#print axioms exp_poly_critical_bound
end EHReflect.Resolution.K497
