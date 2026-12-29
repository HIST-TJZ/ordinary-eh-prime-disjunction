import EHReflect.SharpCollect
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
namespace EHReflect.Resolution.Aux224
open Set MeasureTheory Filter Topology Short Limit Arithmetic
open intervalIntegral
open scoped ContDiff

def gap : ℝ := 1/16384

def pulse (t : ℝ) := Real.smoothTransition (t/gap) * Real.smoothTransition ((1-t)/gap)

def mass : ℝ := ∫ t in (0:ℝ)..1, pulse t

def aux (x : ℝ) := 1-(∫ t in (0:ℝ)..x,pulse t)/mass

theorem gap_pos : 0<gap := by norm_num [gap]
theorem gap_small : gap≤1-gap := by norm_num [gap]

theorem pulse_smooth : ContDiff ℝ ∞ pulse :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.div_const gap)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const gap))

theorem pulse_bounds (x : ℝ) : 0≤pulse x ∧ pulse x≤1 := by
  unfold pulse
  exact ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩

theorem pulse_zero_left {x : ℝ} (h : x≤0) : pulse x=0 := by
  unfold pulse
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg h gap_pos.le),zero_mul]

theorem pulse_zero_right {x : ℝ} (h : 1≤x) : pulse x=0 := by
  unfold pulse
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) gap_pos.le),mul_zero]

theorem pulse_one {x : ℝ} (h : x∈Icc gap (1-gap)) : pulse x=1 := by
  unfold pulse
  rw [Real.smoothTransition.one_of_one_le ((one_le_div gap_pos).mpr h.1),
    Real.smoothTransition.one_of_one_le ((one_le_div gap_pos).mpr (by linarith only [h.2])),mul_one]

theorem mass_lower : 1-2*gap≤mass := by
  have h₁ : (∫ x in gap..1-gap,pulse x)=1-2*gap := by
    calc
      _ = ∫ x in gap..1-gap,(1:ℝ) := intervalIntegral.integral_congr (fun x hx => pulse_one (by simpa only [uIcc_of_le gap_small] using hx))
      _ = _ := by simp; ring
  have h₀ : 0≤∫ x in (0:ℝ)..gap,pulse x :=
    intervalIntegral.integral_nonneg_of_forall gap_pos.le (fun x => (pulse_bounds x).1)
  have h₂ : 0≤∫ x in 1-gap..(1:ℝ),pulse x :=
    intervalIntegral.integral_nonneg_of_forall (by linarith only [gap_pos]) (fun x => (pulse_bounds x).1)
  have hc := pulse_smooth.continuous
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 gap) (hc.intervalIntegrable gap (1-gap))
  have hf := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 (1-gap)) (hc.intervalIntegrable (1-gap) 1)
  unfold mass
  linarith only [h₀,h₁,h₂,he,hf]

theorem mass_pos : 0<mass := by
  have h := mass_lower
  norm_num [gap] at h
  linarith

theorem mass_le : mass≤1 := by
  unfold mass
  calc
    _ ≤ ∫ x in (0:ℝ)..1,(1:ℝ) :=
      intervalIntegral.integral_mono_on zero_le_one (pulse_smooth.continuous.intervalIntegrable 0 1)
        (continuous_const.intervalIntegrable 0 1) (fun x _ => (pulse_bounds x).2)
    _ = _ := by simp

theorem aux_deriv_at (x : ℝ) : HasDerivAt aux (-pulse x/mass) x := by
  have hc := pulse_smooth.continuous
  have he := integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  unfold aux
  convert (hasDerivAt_const x (1:ℝ)).sub (he.div_const mass) using 1 <;> ring

theorem aux_deriv (x : ℝ) : deriv aux x = -pulse x/mass := (aux_deriv_at x).deriv

theorem aux_smooth : ContDiff ℝ ∞ aux := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (aux_deriv_at x).differentiableAt,?_⟩
  rw [show deriv aux = (fun x => -pulse x/mass) from funext aux_deriv]
  exact pulse_smooth.neg.div_const mass

theorem aux_zero_left {x : ℝ} (h : x≤0) : aux x=1 := by
  unfold aux
  have he : (∫ t in (0:ℝ)..x,pulse t)=0 := by
    calc
      _ = ∫ t in (0:ℝ)..x,(0:ℝ) := intervalIntegral.integral_congr (fun t ht => pulse_zero_left (by rw [uIcc_of_ge h] at ht; exact ht.2))
      _ = _ := by simp
  rw [he,zero_div,sub_zero]

theorem aux_zero_right {x : ℝ} (h : 1≤x) : aux x=0 := by
  have hc := pulse_smooth.continuous
  have he : (∫ t in (1:ℝ)..x,pulse t)=0 := by
    calc
      _ = ∫ t in (1:ℝ)..x,(0:ℝ) := intervalIntegral.integral_congr (fun t ht => pulse_zero_right (by rw [uIcc_of_le h] at ht; exact ht.1))
      _ = _ := by simp
  have hf := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 1) (hc.intervalIntegrable 1 x)
  rw [he,add_zero] at hf
  unfold aux
  rw [← hf,← mass,div_self mass_pos.ne',sub_self]

theorem aux_zero : aux 0=1 := aux_zero_left le_rfl

theorem aux_ends : Ends aux := fun _ h => aux_zero_right h

theorem aux_bounds (x : ℝ) : 0≤aux x ∧ aux x≤1 := by
  by_cases h : x≤0
  · rw [aux_zero_left h]; norm_num
  by_cases hx : 1≤x
  · rw [aux_zero_right hx]; norm_num
  have hx₀ : 0≤x := le_of_not_ge h
  have hx₁ : x≤1 := le_of_not_ge hx
  have hc := pulse_smooth.continuous
  have he := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (hc.intervalIntegrable 0 x) (hc.intervalIntegrable x 1)
  have ha := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hx₀ (fun x => (pulse_bounds x).1)
  have hb := intervalIntegral.integral_nonneg_of_forall (μ:=volume) hx₁ (fun x => (pulse_bounds x).1)
  have hle : (∫ t in (0:ℝ)..x,pulse t)≤mass := by unfold mass; linarith
  unfold aux
  constructor
  · exact sub_nonneg.mpr ((div_le_one mass_pos).mpr hle)
  · exact sub_le_self _ (div_nonneg ha mass_pos.le)

theorem aux_negative (x : ℝ) : deriv aux x≤0 := by
  rw [aux_deriv]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (pulse_bounds x).1) mass_pos.le

theorem aux_slope (x : ℝ) : |deriv aux x|≤(8192:ℝ)/8191 := by
  rw [aux_deriv,abs_div,abs_neg,abs_of_nonneg (pulse_bounds x).1,abs_of_pos mass_pos]
  apply (div_le_iff₀ mass_pos).mpr
  have h := mass_lower
  norm_num [gap] at h
  linarith only [(pulse_bounds x).2,mul_le_mul_of_nonneg_left h (by norm_num : 0≤(8192:ℝ)/8191)]

theorem aux_cost (k : ℕ) : ∃ B, SmoothCost k B aux :=
  Four.smooth_cost (b:=1) aux_smooth (fun x hx => aux_ends x hx.le) k

theorem aux_energy : (∫ x in (0:ℝ)..1,(deriv aux x)^2)≤(8192:ℝ)/8191 := by
  have hc := pulse_smooth.continuous
  have hbound : (∫ x in (0:ℝ)..1,(pulse x)^2)≤mass := by
    unfold mass
    apply intervalIntegral.integral_mono_on zero_le_one ((hc.pow 2).intervalIntegrable 0 1) (hc.intervalIntegrable 0 1)
    intro x _
    nlinarith only [(pulse_bounds x).1,(pulse_bounds x).2]
  have he : (∫ x in (0:ℝ)..1,(deriv aux x)^2) = (1/mass^2)*(∫ x in (0:ℝ)..1,(pulse x)^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    change (deriv aux x)^2 = (1/mass^2)*(pulse x)^2
    rw [aux_deriv]
    field_simp [mass_pos.ne']
    <;> ring
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_left hbound (show 0≤1/mass^2 by positivity)
  have h₂ : (1/mass^2)*mass=1/mass := by field_simp [mass_pos.ne'] <;> ring
  rw [h₂] at h₁
  refine h₁.trans ?_
  apply (div_le_iff₀ mass_pos).mpr
  have h := mass_lower
  norm_num [gap] at h
  linarith only [mul_le_mul_of_nonneg_left h (by norm_num : 0≤(8192:ℝ)/8191)]

#print axioms aux_smooth
#print axioms aux_bounds
#print axioms aux_slope
#print axioms aux_cost
#print axioms aux_energy
end EHReflect.Resolution.Aux224
