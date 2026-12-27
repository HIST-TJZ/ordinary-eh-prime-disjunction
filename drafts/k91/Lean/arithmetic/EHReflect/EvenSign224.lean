import EHReflect.Even224

noncomputable section
namespace EHReflect.Resolution.EvenSign224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open scoped ContDiff Convolution
open Base224 (raw_cont raw_bounds raw_even raw_antitone raw_compact ε ε_pos)
open BaseBump224 (κ κ_nn κ_int κ_mass κ_zero κ_even κ_compact κ_smooth κ_abs_antitone)
open Even224 (conv profile conv0_pos)

theorem κ_deriv_odd (x : ℝ) : deriv κ (-x)=-(deriv κ x) := by
  have hd : Differentiable ℝ κ := κ_smooth.differentiable (by simp)
  have he := ((hd (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
  have hfun : (fun t : ℝ => κ (-t))=κ := funext κ_even
  rw [Function.comp_def,hfun] at he
  have hh := he.deriv
  linarith

theorem κ_deriv_neg {x : ℝ} (h : 0≤x) : deriv κ x≤0 := by
  have hf := ((hasDerivAt_id x).div_const ε).pow 2
  have hg := (hasDerivAt_const x (1:ℝ)).sub hf
  have hd : Differentiable ℝ Real.smoothTransition :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).differentiable le_rfl
  have he := ((hd (1-(x/ε)^2)).hasDerivAt.comp x hg).div_const (∫ t,BaseBump224.φ t)
  have hr : deriv κ x=deriv Real.smoothTransition (1-(x/ε)^2)*(0-(2:ℝ)*(x/ε)^1*(1/ε))/(∫ t,BaseBump224.φ t) := by
    simpa only [mul_one] using he.deriv
  rw [hr]
  apply div_nonpos_of_nonpos_of_nonneg _ BaseBump224.φ_mass_pos.le
  apply mul_nonpos_of_nonneg_of_nonpos (Sharp.monotone_slope _)
  exact sub_nonpos.mpr (by have := ε_pos; positivity)

theorem raw_abs_antitone {x y : ℝ} (h : |x|≤|y|) : Base224.raw y≤Base224.raw x := by
  have he (t : ℝ) : Base224.raw |t|=Base224.raw t := by
    by_cases ht : 0≤t
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg (lt_of_not_ge ht),raw_even]
  rw [← he y,← he x]
  exact raw_antitone (mem_Ici.mpr (abs_nonneg _)) (mem_Ici.mpr (abs_nonneg _)) h

theorem sign_pair {x : ℝ} (hx : 0≤x) (t : ℝ) :
    deriv κ t*(Base224.raw (x-t)-Base224.raw (x+t))≤0 := by
  by_cases ht : 0≤t
  · apply mul_nonpos_of_nonpos_of_nonneg (κ_deriv_neg ht)
    apply sub_nonneg.mpr
    apply raw_abs_antitone
    rw [abs_of_nonneg (add_nonneg hx ht)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have hnt : 0≤-t := neg_nonneg.mpr (le_of_not_ge ht)
    have hder := κ_deriv_neg hnt
    rw [κ_deriv_odd] at hder
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith only [hder])
    apply sub_nonpos.mpr
    apply raw_abs_antitone
    rw [abs_of_nonneg (sub_nonneg.mpr (by linarith))]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem conv_deriv (x : ℝ) : deriv conv x=∫ t,deriv κ t*Base224.raw (x-t) := by
  unfold conv
  exact (κ_compact.hasDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (κ_smooth.of_le (by simp) : ContDiff ℝ 1 κ)
    raw_cont.locallyIntegrable x).deriv

theorem deriv_int (x : ℝ) : Integrable (fun t => deriv κ t*Base224.raw (x-t)) := by
  have hd : Continuous (deriv κ) := (κ_smooth.continuous_deriv (by simp))
  apply Continuous.integrable_of_hasCompactSupport
  · exact hd.mul (raw_cont.comp (continuous_const.sub continuous_id))
  · have hc : HasCompactSupport (deriv κ) := κ_compact.deriv
    exact hc.mul_right (f':=fun t => Base224.raw (x-t))

theorem conv_deriv_neg {x : ℝ} (hx : 0≤x) : deriv conv x≤0 := by
  rw [conv_deriv]
  have hi := deriv_int x
  have he : (∫ t, deriv κ t*Base224.raw (x-t))=
      ∫ t, -(deriv κ t)*Base224.raw (x+t) := by
    rw [← integral_neg_eq_self (fun t => deriv κ t*Base224.raw (x-t))]
    congr 1
    funext t
    rw [κ_deriv_odd,sub_neg_eq_add]
  have hj : Integrable (fun t => -(deriv κ t)*Base224.raw (x+t)) := by
    have h := hi.comp_neg
    convert h using 1
    funext t
    rw [κ_deriv_odd,sub_neg_eq_add]
  have hsum : (∫ t,deriv κ t*Base224.raw (x-t))+
      (∫ t,-deriv κ t*Base224.raw (x+t))≤0 := by
    rw [← integral_add hi hj]
    apply integral_nonpos
    intro t
    have hh := sign_pair hx t
    change deriv κ t*Base224.raw (x-t)+ -deriv κ t*Base224.raw (x+t)≤0
    linarith only [hh]
  linarith only [he,hsum]

theorem profile_deriv_neg {x : ℝ} (hx : 0≤x) : deriv profile x≤0 := by
  have hd : Differentiable ℝ conv := Even224.conv_smooth.differentiable (by simp)
  have he := ((hd ((1+ε)*x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_mul (1+ε))).div_const (conv 0)
  have hh : deriv profile x = deriv conv ((1+ε)*x)*(1+ε)/conv 0 := by
    simpa only [mul_one] using he.deriv
  rw [hh]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (conv_deriv_neg (mul_nonneg (by linarith [ε_pos]) hx)) (by linarith [ε_pos])) conv0_pos.le

#print axioms profile_deriv_neg
end EHReflect.Resolution.EvenSign224
