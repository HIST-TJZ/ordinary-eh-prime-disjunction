import EHReflect.K497SplitPulse
import EHReflect.ABudgetCurvatureFinish
noncomputable section
namespace EHReflect.Resolution.ABudget
open Interval Leibniz Arithmetic Short Set MeasureTheory

theorem revFirst54 {j : ℕ} (hj : j=2∨j=3) (x : ℝ) (hx : 0≤x) : |revFirst j x|≤54 := by
  rcases le_or_gt x (3/4) with h|h
  · let t:=2*x
    let z:=3-4*x
    have ht : 0≤t := by dsimp [t]; positivity
    have ht' : t≤3/2 := by dsimp [t]; linarith
    have h0 : |Real.smoothTransition z|≤1 := by
      rw [abs_of_nonneg (Real.smoothTransition.nonneg z)]
      exact Real.smoothTransition.le_one z
    have h1 := firstGlobal3 z
    have hpow (n : ℕ) : |t^n|≤(3/2:ℝ)^n := by
      rw [abs_of_nonneg (pow_nonneg ht _)]
      exact pow_le_pow_left₀ ht ht' n
    have bound (v C : ℝ) (n : ℕ) (hc : 0≤C) (k : ℝ) (hv : |v|≤k) :
        |C*t^n*v| ≤ C*(3/2)^n*k := by
      rw [abs_mul,abs_mul,abs_of_nonneg hc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hpow n) hc) hv (abs_nonneg _) (by positivity)
    have b1a := bound (Real.smoothTransition z) (2*(j:ℝ)) (j-1) (by positivity) 1 h0
    have b1b := bound (D 1 Real.smoothTransition z) 4 j (by norm_num) 3 h1
    have b1' : |revFirst j x|≤2*j*(3/2:ℝ)^(j-1)+4*(3/2:ℝ)^j*3 := by
      unfold revFirst
      refine (abs_sub _ _).trans ?_
      simpa only [t,z,mul_one] using add_le_add b1a b1b
    rcases hj with rfl|rfl <;> exact b1'.trans (by norm_num)
  · have hz : 3-4*x<0 := by linarith
    have h0 := Real.smoothTransition.zero_of_nonpos hz.le
    have h1 := transitionD_left 1 _ hz
    norm_num [revFirst,h0,h1]

theorem reverse_energy_base {j : ℕ} (hj : j=2∨j=3) : energy497 (reversePower j)≤2999 := by
  unfold energy497
  simp_rw [(revFirst_deriv hj _).deriv]
  have hc : Continuous (revFirst j) := continuous_iff_continuousAt.mpr fun x=>(revSecond_deriv hj x).continuousAt
  have hm := intervalIntegral.integral_mono_on (μ:=volume) (by norm_num : (0:ℝ)≤1) ((hc.pow 2).intervalIntegrable 0 1)
    ((continuous_const : Continuous (fun _ : ℝ=>(54:ℝ)^2)).intervalIntegrable 0 1)
    (fun x hx => by rw [← sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) (revFirst54 hj x hx.1) 2)
  exact hm.trans (by norm_num [intervalIntegral.integral_const])

theorem revSecond_left {j : ℕ} (hj : j=2∨j=3) (x : ℝ) (hx : 0≤x) (hx' : x<1/2) : |revSecond j x|≤24 := by
  have hz : 1<3-4*x := by linarith
  have h0 := Real.smoothTransition.one_of_one_le hz.le
  have h1 := transitionD_right 0 _ hz
  have h2 := transitionD_right 1 _ hz
  have ht : 0≤2*x := by positivity
  have ht' : 2*x≤1 := by linarith
  rw [revSecond,h0,h1,h2,mul_zero,mul_zero,sub_zero,add_zero,mul_one]
  rcases hj with rfl|rfl <;> norm_num at *
  rw [abs_of_nonneg (by positivity)]
  linarith

theorem revSecond_right (j : ℕ) (x : ℝ) (hx : 3/4<x) : revSecond j x=0 := by
  have hz : 3-4*x<0 := by linarith
  have h0 := Real.smoothTransition.zero_of_nonpos hz.le
  have h1 := transitionD_left 1 _ hz
  have h2 := transitionD_left 2 _ hz
  simp [revSecond,h0,h1,h2]

theorem second_edge_left {j : ℕ} (hj : j=2∨j=3) :
    (∫ x in (0:ℝ)..(1/2),(revSecond j x)^2)≤288 := by
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) (by norm_num : (0:ℝ)≤1/2)
    (((revSecond_cont j).pow 2).intervalIntegrable 0 (1/2))
    ((continuous_const : Continuous (fun _ : ℝ=>(24:ℝ)^2)).intervalIntegrable 0 (1/2))
    (fun x hx=>by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (revSecond_left hj x hx.1.le hx.2) 2)
  norm_num [intervalIntegral.integral_const] at hm ⊢; exact hm

theorem second_edge_right (j : ℕ) : (∫ x in (3/4:ℝ)..1,(revSecond j x)^2)≤0 := by
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) (by norm_num : (3/4:ℝ)≤1)
    (((revSecond_cont j).pow 2).intervalIntegrable (3/4) 1)
    ((continuous_const : Continuous (fun _ : ℝ=>(0:ℝ))).intervalIntegrable (3/4) 1)
    (fun x hx=>by simp [revSecond_right j x hx.1])
  simpa using hm

#print axioms reverse_energy_base
#print axioms second_edge_left
#print axioms second_edge_right
end EHReflect.Resolution.ABudget
