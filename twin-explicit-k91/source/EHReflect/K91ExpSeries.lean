import EHReflect.K91ExpKernel
import Mathlib.Analysis.SpecialFunctions.Exponential
noncomputable section
namespace EHReflect
open Finset MeasureTheory Set Filter Topology Moments
open Moments.Coupled

def seriesCoeff91 (L x : ℝ) (k : ℕ) : ℝ :=
  (q91 k / k) * (2*L)^k * term (k-1) x

theorem coeff91_nn {L x : ℝ} (hL : 0≤L) (hx : 0≤x) (k : ℕ) :
    0≤seriesCoeff91 L x k := by
  unfold seriesCoeff91 term
  exact mul_nonneg (mul_nonneg (div_nonneg (q91_nn _) (by positivity)) (by positivity)) (by positivity)

theorem coeff91_eq {L x : ℝ} (hx : x≠0) (k : ℕ) (hk : 0<k) :
    seriesCoeff91 L x k =
      (((2*L*x)^k/(k.factorial:ℝ))-2*((L*x)^k/(k.factorial:ℝ)))/x := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  unfold seriesCoeff91 q91 term
  simp only [Nat.succ_ne_zero,if_false,zpow_one,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  rw [mul_pow,mul_pow]
  have hp : (j.factorial:ℝ)≠0 := by positivity
  field_simp
  ring

theorem atomSeries91 (L x : ℝ) (hx : 0<x) :
    HasSum (seriesCoeff91 L x) (atom91 L x) := by
  have H (y : ℝ) : HasSum (fun k : ℕ => y^k/(k.factorial:ℝ)) (Real.exp y) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ y
  have HH := (H (2*L*x)).sub ((H (L*x)).mul_left (2:ℝ))
  let g := fun k : ℕ => (2*L*x)^k/(k.factorial:ℝ)-2*((L*x)^k/(k.factorial:ℝ))
  have H₁ : HasSum (fun j=>g (j+1)) (Real.exp (2*L*x)-2*Real.exp (L*x)+1) := by
    apply (hasSum_nat_add_iff 1).mpr
    have he : Real.exp (2*L*x)-2*Real.exp (L*x)+1+(∑ i ∈ range 1,g i)= Real.exp (2*L*x)-2*Real.exp (L*x) := by simp [g]; ring
    rw [he]
    exact HH
  have H₂ := H₁.mul_right (1/x)
  have ee : (fun j : ℕ => g (j+1)*(1/x)) = (fun j=>seriesCoeff91 L x (j+1)) := by
    funext j
    rw [coeff91_eq hx.ne' _ (Nat.succ_pos j)]
    change (((2*L*x)^(j+1)/( (j+1).factorial:ℝ))-2*((L*x)^(j+1)/((j+1).factorial:ℝ)))*(1/x) = _
    simp only [div_eq_mul_inv,one_mul]
  rw [ee] at H₂
  have hzero : seriesCoeff91 L x 0=0 := by simp [seriesCoeff91,q91_zero]
  have H₃ := (hasSum_nat_add_iff 1).mp H₂
  simp only [sum_range_one,hzero,add_zero] at H₃
  have he : (Real.exp (2*L*x)-2*Real.exp (L*x)+1)*(1/x) = atom91 L x := by
    unfold atom91
    rw [show 2*L*x=L*x+L*x by ring,Real.exp_add]
    ring
  rw [← he]
  exact H₃

#print axioms atomSeries91
end EHReflect
