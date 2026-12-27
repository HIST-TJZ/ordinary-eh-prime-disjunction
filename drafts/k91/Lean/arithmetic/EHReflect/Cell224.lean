import EHReflect.Aux224
import EHReflect.Gram224

noncomputable section
namespace EHReflect.Resolution.Cell224
open Set MeasureTheory Filter Topology Short
open scoped ContDiff
open Aux224 (aux aux_smooth aux_bounds aux_zero_left aux_zero_right aux_deriv pulse_zero_left pulse_zero_right aux_energy)

def cell (a h : ℝ) (x : ℝ) := aux ((x-a)/h)

theorem cell_smooth (a h : ℝ) : ContDiff ℝ ∞ (cell a h) :=
  aux_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem cell_one {a h x : ℝ} (hh : 0<h) (hx : x≤a) : cell a h x=1 :=
  aux_zero_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le)

theorem cell_zero {a h x : ℝ} (hh : 0<h) (hx : a+h≤x) : cell a h x=0 :=
  aux_zero_right ((one_le_div hh).mpr (by linarith))

theorem cell_bounds (a h x : ℝ) : 0≤cell a h x ∧ cell a h x≤1 := aux_bounds _

theorem cell_cost {a h : ℝ} (hh : 0<h) (ha : a+h≤1) (k : ℕ) : ∃ B,SmoothCost k B (cell a h) :=
  Four.smooth_cost (b:=1) (cell_smooth a h) (fun x hx => cell_zero hh (ha.trans hx.le)) k

theorem cell_ends {a h : ℝ} (hh : 0<h) (ha : a+h≤1) : Ends (cell a h) :=
  fun _ hx => cell_zero hh (ha.trans hx)

theorem cell_deriv (a h x : ℝ) :
    deriv (cell a h) x=deriv aux ((x-a)/h)/h := by
  have he := (Aux224.aux_deriv_at ((x-a)/h)).comp x
    (((hasDerivAt_id x).sub (hasDerivAt_const x a)).div_const h)
  rw [← aux_deriv] at he
  have hr := he.deriv
  convert hr using 1 <;> ring

theorem deriv_zero_left {a h x : ℝ} (hh : 0<h) (hx : x≤a) : deriv (cell a h) x=0 := by
  rw [cell_deriv,aux_deriv,pulse_zero_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hh.le)]
  simp

theorem deriv_zero_right {a h x : ℝ} (hh : 0<h) (hx : a+h≤x) : deriv (cell a h) x=0 := by
  rw [cell_deriv,aux_deriv,pulse_zero_right ((one_le_div hh).mpr (by linarith))]
  simp

theorem grid_ortho {h : ℝ} (hh : 0<h) {i j : ℕ} (hne : i≠j) (x : ℝ) :
    deriv (cell (i*h) h) x*deriv (cell (j*h) h) x=0 := by
  rcases lt_or_gt_of_ne hne with hij|hji
  · have he : (i:ℝ)*h+h≤ j *h := by
      have h := mul_le_mul_of_nonneg_right (show (i:ℝ)+1≤ j by exact_mod_cast hij) hh.le
      linarith only [h]
    by_cases hx : x≤ j *h
    · rw [deriv_zero_left hh hx,mul_zero]
    · rw [deriv_zero_right hh (he.trans (le_of_not_ge hx)),zero_mul]
  · have he : (j:ℝ)*h+h≤ i *h := by
      have h := mul_le_mul_of_nonneg_right (show (j:ℝ)+1≤ i by exact_mod_cast hji) hh.le
      linarith only [h]
    by_cases hx : x≤ i *h
    · rw [deriv_zero_left hh hx,zero_mul]
    · rw [deriv_zero_right hh (he.trans (le_of_not_ge hx)),mul_zero]

theorem cell_energy {a h : ℝ} (hh : 0<h) (ha : 0≤a) (hb : a+h≤1) :
    energy497 (cell a h)≤(8192:ℝ)/8191/h := by
  have hc := ((cell_smooth a h).continuous_deriv (by simp)).pow 2
  have h₀ : (∫ x in (0:ℝ)..a,(deriv (cell a h) x)^2)=0 := by
    calc
      _ = ∫ x in (0:ℝ)..a,(0:ℝ) := intervalIntegral.integral_congr fun x hx => by
        have hx' : x≤a := (by simpa only [uIcc_of_le ha] using hx : x∈Icc 0 a).2
        change (deriv (cell a h) x)^2=0
        rw [deriv_zero_left hh hx',zero_pow (by norm_num)]
      _ = _ := by simp
  have h₁ : (∫ x in a+h..(1:ℝ),(deriv (cell a h) x)^2)=0 := by
    calc
      _ = ∫ x in a+h..(1:ℝ),(0:ℝ) := intervalIntegral.integral_congr fun x hx => by
        have hx' : a+h≤x := (by simpa only [uIcc_of_le hb] using hx : x∈Icc (a+h) 1).1
        change (deriv (cell a h) x)^2=0
        rw [deriv_zero_right hh hx',zero_pow (by norm_num)]
      _ = _ := by simp
  have he := intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a (a+h))
  have hf := intervalIntegral.integral_add_adjacent_intervals
    (μ:=volume) (hc.intervalIntegrable 0 (a+h)) (hc.intervalIntegrable (a+h) 1)
  have hmid : (∫ x in a..a+h,(deriv (cell a h) x)^2)=
      (1/h)*(∫ x in (0:ℝ)..1,(deriv aux x)^2) := by
    simp_rw [cell_deriv,div_pow]
    rw [intervalIntegral.integral_div]
    have hchange := intervalIntegral.integral_comp_mul_left (f:=fun x => (deriv aux x)^2)
      (a:=0) (b:=1) (c:=h) hh.ne'
    -- direct affine substitution via intervalIntegral.integral_comp_sub_right and multiply.
    have hg := intervalIntegral.integral_comp_sub_right (f:=fun t => (deriv aux (t/h))^2)
      (a:=a) (b:=a+h) a
    rw [hg]
    simp only [sub_self,add_sub_cancel_left]
    rw [show (fun x : ℝ => (deriv aux (x/h))^2) = (fun x => (deriv aux (h⁻¹*x))^2) from by
      funext x; rw [div_eq_inv_mul]]
    rw [intervalIntegral.integral_comp_mul_left (f:=fun x => (deriv aux x)^2) (inv_ne_zero hh.ne')]
    simp only [mul_zero,inv_inv,smul_eq_mul]
    rw [inv_mul_cancel₀ hh.ne']
    field_simp [hh.ne'] <;> ring
  unfold energy497
  rw [h₀,zero_add] at he
  rw [h₁,add_zero] at hf
  rw [← hf,← he,hmid]
  have hh' := mul_le_mul_of_nonneg_left aux_energy (show 0≤1/h by positivity)
  convert hh' using 1
  ring

#print axioms grid_ortho
#print axioms cell_energy
end EHReflect.Resolution.Cell224
