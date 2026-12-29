import EHReflect.MaskCosTaylor91
import Mathlib.Data.Complex.ExponentialBounds
noncomputable section
namespace EHReflect.MaskFourier91
open Finset MeasureTheory Set Filter
set_option maxHeartbeats 1000000

def aKernel (x : ℝ) := (1-Real.cos x)/x
def A (T : ℝ) := ∫ x in (0:ℝ)..T,aKernel x
def aPolyKernel (x : ℝ) := ∑ k∈range 50,(-1:ℝ)^k*x^(2*k+1)/((2*k+2).factorial:ℝ)
def aPoly (x : ℝ) := ∑ k∈range 50,(-1:ℝ)^k*x^(2*k+2)/(((2*k+2:ℕ):ℝ)*((2*k+2).factorial:ℝ))
def aErr (T : ℝ) := 2*T^102/(102*((102:ℕ).factorial:ℝ))

theorem aPolyKernel_cont : Continuous aPolyKernel := by
  unfold aPolyKernel
  apply continuous_finset_sum
  intro k _
  fun_prop

theorem aPolyKernel_eq {x : ℝ} (hx : 0<x) : aPolyKernel x=(1-cpoly x)/x := by
  unfold aPolyKernel cpoly
  rw [show (∑ n∈range 51,cterm x n)=(∑ k∈range 50,cterm x (k+1))+cterm x 0 from by rw [sum_range_succ']]
  have h0 : cterm x 0=1 := by simp [cterm]
  rw [h0]
  rw [show (1-((∑ k∈range 50,cterm x (k+1))+1))/x=-(∑ k∈range 50,cterm x (k+1))/x from by ring,
    ←sum_neg_distrib,sum_div]
  apply sum_congr rfl
  intro k _
  unfold cterm
  rw [show 2*(k+1)=2*k+2 from by omega,pow_succ' x (2*k+1),pow_succ (-1:ℝ) k]
  field_simp [hx.ne']
  <;> ring

theorem a_point_err {x : ℝ} (hx : 0≤x) (hx' : x≤20) :
    |aKernel x-aPolyKernel x|≤2*x^101/((102:ℕ).factorial:ℝ) := by
  rcases eq_or_lt_of_le hx with rfl|h
  · simp [aKernel,aPolyKernel]
  rw [aPolyKernel_eq h,aKernel,←sub_div,abs_div,abs_of_pos h]
  have he : 1-Real.cos x-(1-cpoly x)=-(Real.cos x-cpoly x) := by ring
  rw [he,abs_neg]
  refine (div_le_div_of_nonneg_right (cos_remainder hx hx') h.le).trans_eq ?_
  field_simp [h.ne']
  ring

theorem a_int_small {T : ℝ} (hT : 0≤T) (hT' : T≤20) :
    IntervalIntegrable aKernel volume 0 T := by
  have hp := aPolyKernel_cont.intervalIntegrable (μ:=volume) 0 T
  have he : IntervalIntegrable (fun x=>2*x^101/((102:ℕ).factorial:ℝ)) volume 0 T :=
    (show Continuous (fun x:ℝ=>2*x^101/((102:ℕ).factorial:ℝ)) from by fun_prop).intervalIntegrable _ _
  have hi : IntervalIntegrable (fun x=>aKernel x-aPolyKernel x) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT] at he ⊢
    apply he.mono'
    · exact (((continuous_const.sub Real.continuous_cos).measurable.div measurable_id).sub aPolyKernel_cont.measurable).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]
      exact a_point_err hx.1 (hx.2.trans hT')
  convert hi.add hp using 1
  funext x
  ring

theorem a_int {T : ℝ} (hT : 0≤T) : IntervalIntegrable aKernel volume 0 T := by
  by_cases h : T≤20
  · exact a_int_small hT h
  have h1 : IntervalIntegrable aKernel volume 0 20 := a_int_small (by norm_num) le_rfl
  have hc : ContinuousOn aKernel (Icc 20 T) :=
    (continuous_const.sub Real.continuous_cos).continuousOn.div continuous_id.continuousOn (fun x hx=>by have:=hx.1;positivity)
  exact h1.trans (hc.intervalIntegrable_of_Icc (le_of_not_ge h))

theorem a_poly_int (T : ℝ) : (∫ x in (0:ℝ)..T,aPolyKernel x)=aPoly T := by
  unfold aPolyKernel aPoly
  rw [intervalIntegral.integral_finset_sum (s:=range 50) (f:=fun k x=>(-1:ℝ)^k*x^(2*k+1)/((2*k+2).factorial:ℝ))
      (fun k _=>(show Continuous (fun x:ℝ=>(-1:ℝ)^k*x^(2*k+1)/((2*k+2).factorial:ℝ)) from by fun_prop).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro k _
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
  have h : 2*k+1+1=2*k+2 := by omega
  rw [h,zero_pow (by omega),sub_zero]
  push_cast
  field_simp <;> ring <;> simp

theorem a_approx {T : ℝ} (hT : 0≤T) (hT' : T≤20) : |A T-aPoly T|≤aErr T := by
  unfold A aErr
  rw [←a_poly_int,←intervalIntegral.integral_sub (a_int_small hT hT') (aPolyKernel_cont.intervalIntegrable _ _)]
  rw [←Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hT).trans ?_
  have he := (show Continuous (fun x:ℝ=>2*x^101/((102:ℕ).factorial:ℝ)) from by fun_prop).intervalIntegrable (μ:=volume) 0 T
  have hi := ((a_int_small hT hT').sub (aPolyKernel_cont.intervalIntegrable (μ:=volume) 0 T)).norm
  refine (intervalIntegral.integral_mono_on hT hi he (fun x hx=>by simpa only [Real.norm_eq_abs] using a_point_err hx.1 (hx.2.trans hT'))).trans_eq ?_
  rw [intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring

def J (T : ℝ) := ∫ x in (0:ℝ)..T,4*(1-Real.cos x)^2/x
theorem j_integrand (x : ℝ) : 4*(1-Real.cos x)^2/x=8*aKernel x-4*aKernel (2*x) := by
  by_cases hx : x=0
  · simp [hx,aKernel]
  unfold aKernel
  rw [Real.cos_two_mul]
  field_simp [hx]
  ring

theorem J_eq {T : ℝ} (hT : 0≤T) : J T=8*A T-2*A (2*T) := by
  unfold J A
  simp_rw [j_integrand]
  have hi := a_int (show 0≤2*T by positivity)
  have hscaled : IntervalIntegrable (fun x=>aKernel (2*x)) volume 0 T := by
    simpa using (hi.comp_mul_left 2)
  rw [intervalIntegral.integral_sub ((a_int hT).const_mul _) (hscaled.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left (f:=aKernel) (by norm_num : (2:ℝ)≠0)]
  norm_num
  ring

theorem J_mono {a b : ℝ} (ha : 0≤a) (hab : a≤b) : J a≤J b := by
  have hj : IntervalIntegrable (fun x=>4*(1-Real.cos x)^2/x) volume 0 b := by
    simp_rw [j_integrand]
    have hi := a_int (show 0≤2*b by linarith)
    have hscaled : IntervalIntegrable (fun x=>aKernel (2*x)) volume 0 b := by
      simpa using (hi.comp_mul_left 2)
    exact ((a_int (ha.trans hab)).const_mul _).sub (hscaled.const_mul _)
  have h1 : IntervalIntegrable (fun x=>4*(1-Real.cos x)^2/x) volume 0 a :=
    hj.mono_set (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans hab)];exact Icc_subset_Icc_right hab)
  have h2 : IntervalIntegrable (fun x=>4*(1-Real.cos x)^2/x) volume a b :=
    hj.mono_set (by rw [uIcc_of_le hab,uIcc_of_le (ha.trans hab)];exact Icc_subset_Icc_left ha)
  have hn : 0≤∫ x in a..b,4*(1-Real.cos x)^2/x :=
    intervalIntegral.integral_nonneg hab (fun x hx=>div_nonneg (by positivity) (ha.trans hx.1))
  unfold J
  linarith [intervalIntegral.integral_add_adjacent_intervals h1 h2]

theorem J_upper_poly {T : ℝ} (hT : 0≤T) (hT' : T≤10) :
    J T≤8*aPoly T-2*aPoly (2*T)+8*aErr T+2*aErr (2*T) := by
  rw [J_eq hT]
  have h1:=abs_le.mp (a_approx hT (by linarith))
  have h2:=abs_le.mp (a_approx (show 0≤2*T by positivity) (by linarith))
  linarith
#print axioms J_upper_poly
#print axioms J_mono
end EHReflect.MaskFourier91
