import EHReflect.HybridConv91
import EHReflect.HybridPiece91
noncomputable section
namespace EHReflect.Arithmetic.Hybrid91
open MeasureTheory Set Filter Topology
open scoped ContDiff Convolution
open Resolution.BaseBump224 (κ κ_nn κ_int κ_mass)

theorem rawD_bound91 (x : ℝ) : |rawD x|≤25/2 := by
  by_cases hl : x≤left
  · rw [rawD_zero_left hl,abs_zero];norm_num
  by_cases hr : right≤x
  · rw [rawD_zero_right hr,abs_zero];norm_num
  have h : x∈Icc left right := ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩
  rw [rawD_middle h, taperP1]
  have hq : 0≤q x ∧ q x≤1 := by
    unfold q
    exact ⟨div_nonneg (sub_nonneg.mpr h.1) span_pos.le,
      (div_le_one span_pos).mpr (by unfold span;linarith only [h.2])⟩
  have hu : 0≤q x*(1-q x) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have hv : q x*(1-q x)≤1/4 := by nlinarith only [sq_nonneg (q x-1/2)]
  have hw := pow_le_pow_left₀ hu hv 2
  have hn : -30*(q x)^2*(1-q x)^2/span≤0 := div_nonpos_of_nonpos_of_nonneg (by exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _)) span_pos.le
  rw [abs_of_nonpos hn]
  norm_num [span,left,right] at *
  nlinarith only [hw]

theorem rawDD_bound91 (x : ℝ) : |rawDD x|≤800/3 := by
  by_cases hl : x≤left
  · rw [rawDD_zero_left hl,abs_zero];norm_num
  by_cases hr : right≤x
  · rw [rawDD_zero_right hr,abs_zero];norm_num
  have h : x∈Icc left right := ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hr).le⟩
  rw [rawDD_middle h,taperP2]
  have hq : 0≤q x ∧ q x≤1 := by
    unfold q
    exact ⟨div_nonneg (sub_nonneg.mpr h.1) span_pos.le,
      (div_le_one span_pos).mpr (by unfold span;linarith only [h.2])⟩
  let v := |1-2*q x|
  have hv : 0≤v ∧ v≤1 := ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [hq.2],by linarith only [hq.1]⟩⟩
  have hV : v-v^3≤2/5 := by
    by_cases h : v≤2/5
    · nlinarith only [h,pow_nonneg hv.1 3]
    · have H := mul_nonneg (sq_nonneg (v-3/5)) (show 0≤v+6/5 by linarith only [hv.1])
      nlinarith only [H,lt_of_not_ge h]
  have hu : 0≤q x*(1-q x) := mul_nonneg hq.1 (sub_nonneg.mpr hq.2)
  have he : v^2=(1-2*q x)^2 := sq_abs _
  have hh : q x*(1-q x)*v≤1/10 := by
    have H := congrArg (fun z:ℝ=>z*v) he
    dsimp at H
    nlinarith only [H,hV]
  rw [abs_div,abs_mul,abs_mul,abs_mul,abs_of_nonneg hq.1,abs_of_nonneg (sub_nonneg.mpr hq.2)]
  dsimp [v] at hh
  norm_num [span,left,right,abs_of_nonneg (show (0:ℝ)≤9/400 by norm_num)]
  nlinarith only [hh]

theorem conv_bound91 {F : ℝ→ℝ} (hF : Continuous F) {C : ℝ} (h : ∀ x,|F x|≤C) (x : ℝ) :
    |(κ ⋆ F) x|≤C := by
  change |∫ t,κ t*F (x-t)|≤C
  have hI : Integrable (fun t=>κ t*F (x-t)) := by
    simp_rw [mul_comm (κ _)]
    exact κ_int.bdd_mul (hF.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      ⟨C,fun t=>by simpa only [Real.norm_eq_abs] using h (x-t)⟩
  have H := abs_integral_le_integral_abs (f:=fun t=>κ t*F (x-t)) (μ:=volume)
  have hM := integral_mono hI.abs (κ_int.mul_const C)
    (fun t=>by
      rw [abs_mul,abs_of_nonneg (κ_nn t)]
      exact mul_le_mul_of_nonneg_left (h (x-t)) (κ_nn t))
  rw [integral_mul_const,κ_mass,one_mul] at hM
  exact H.trans hM

theorem taperPrime_bound91 (x : ℝ) : |deriv taper x|≤25/2 := by
  rw [taper_d]
  exact conv_bound91 rawD_cont rawD_bound91 x

theorem taperDouble_bound91 (x : ℝ) : |deriv (deriv taper) x|≤800/3 := by
  rw [taper_dd]
  exact conv_bound91 rawDD_cont rawDD_bound91 x
#print axioms taperPrime_bound91
#print axioms taperDouble_bound91
end EHReflect.Arithmetic.Hybrid91
