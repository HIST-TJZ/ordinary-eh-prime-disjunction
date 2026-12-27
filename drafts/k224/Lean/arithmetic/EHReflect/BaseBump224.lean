import EHReflect.Base224

noncomputable section
namespace EHReflect.Resolution.BaseBump224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open scoped ContDiff Convolution
open Base224 (ε ε_pos)

def φ (x : ℝ) := Real.smoothTransition (1-(x/ε)^2)

theorem φ_smooth : ContDiff ℝ ∞ φ :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_id.div_const ε).pow 2))

theorem φ_nn (x : ℝ) : 0≤φ x := Real.smoothTransition.nonneg _

theorem φ_at_zero : φ 0=1 := by
  unfold φ
  apply Real.smoothTransition.one_of_one_le
  simp

theorem φ_even (x : ℝ) : φ (-x)=φ x := by
  unfold φ
  congr 1
  ring

theorem φ_zero {x : ℝ} (h : ε≤|x|) : φ x=0 := by
  unfold φ
  apply Real.smoothTransition.zero_of_nonpos
  rw [← sq_abs]
  have hh : 1≤|x/ε| := by
    rw [abs_div,abs_of_pos ε_pos]
    exact (one_le_div ε_pos).mpr h
  nlinarith only [hh,sq_nonneg (|x/ε|-1)]

theorem φ_compact : HasCompactSupport φ := by
  apply HasCompactSupport.intro (K:=Icc (-ε) ε) isCompact_Icc
  intro x hx
  apply φ_zero
  by_contra! hh
  exact hx ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩

theorem φ_int : Integrable φ := φ_smooth.continuous.integrable_of_hasCompactSupport φ_compact

theorem φ_mass_pos : 0<∫ x,φ x := by
  exact φ_smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero φ_compact φ_nn (x:=0) (by rw [φ_at_zero]; norm_num)

def κ (x : ℝ) := φ x/(∫ t,φ t)

theorem κ_smooth : ContDiff ℝ ∞ κ := φ_smooth.div_const _

theorem κ_compact : HasCompactSupport κ := by
  apply HasCompactSupport.intro (K:=Icc (-ε) ε) isCompact_Icc
  intro x hx
  unfold κ
  rw [φ_zero,zero_div]
  by_contra! hh
  exact hx ⟨(abs_lt.mp hh).1.le,(abs_lt.mp hh).2.le⟩

theorem κ_int : Integrable κ := κ_smooth.continuous.integrable_of_hasCompactSupport κ_compact

theorem κ_mass : ∫ x,κ x=1 := by
  unfold κ
  rw [integral_div,div_self φ_mass_pos.ne']

theorem κ_nn (x : ℝ) : 0≤κ x := div_nonneg (φ_nn x) φ_mass_pos.le

theorem κ_zero {x : ℝ} (h : ε≤|x|) : κ x=0 := by rw [κ,φ_zero h,zero_div]
theorem κ_even (x : ℝ) : κ (-x)=κ x := by unfold κ; rw [φ_even]

theorem transition_mono : Monotone Real.smoothTransition := by
  apply monotone_of_deriv_nonneg
  · exact (Real.smoothTransition.contDiff : ContDiff ℝ 1 Real.smoothTransition).differentiable le_rfl
  · exact Sharp.monotone_slope

theorem κ_abs_antitone {x y : ℝ} (h : |x|≤|y|) : κ y≤κ x := by
  unfold κ φ
  apply div_le_div_of_nonneg_right _ φ_mass_pos.le
  apply transition_mono
  have hh : |x/ε|≤|y/ε| := by
    simp only [abs_div,abs_of_pos ε_pos]
    exact div_le_div_of_nonneg_right h ε_pos.le
  rw [← sq_abs (x/ε),← sq_abs (y/ε)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr hh) (add_nonneg (abs_nonneg (y/ε)) (abs_nonneg (x/ε)))]

#print axioms κ_smooth
#print axioms κ_mass
#print axioms κ_abs_antitone
end EHReflect.Resolution.BaseBump224
