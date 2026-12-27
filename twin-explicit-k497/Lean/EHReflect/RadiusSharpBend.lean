import EHReflect.RadiusSharpActualJet
import EHReflect.ABudgetLowDerivative
import EHReflect.RadiusFastProfile
noncomputable section
namespace EHReflect.Resolution.Radius
open Filter Topology Set Finset Grid Four Mirror Moments Leibniz

theorem turn_bend26 (x : ℝ) : |deriv (deriv turn) x|≤26 := by
  change |D 2 turn x|≤26
  rw [turnDerivative 1]
  rcases lt_or_ge x (1/2) with h|h
  · rw [transition_flatL 1 _ (by linarith),transition_flatL 0 _ (by linarith)]
    norm_num
  rcases le_or_gt x (3/2) with hu|hu
  · have hx : x-1/2 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith⟩
    have h1 := ABudget.firstDerivative3 _ hx
    have h2 := ABudget.secondDerivative13 _ hx
    refine (abs_add_le _ _).trans ?_
    norm_num only [Nat.cast_one,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤(1:ℝ)+1)]
    rw [abs_of_nonneg (by linarith : 0≤x)]
    have ht := mul_le_mul hu h2 (abs_nonneg _) (by norm_num : (0:ℝ)≤3/2)
    norm_num only [abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith only [ht,h1]
  · rw [transition_flatR 1 _ (by linarith),transition_flatR 0 _ (by linarith)]
    norm_num

theorem approx_bend26 (n : ℕ) : Bend (approximant n) (26/width n) := by
  refine ⟨(approx_bend n).first,⟨(approx_bend n).second.1,?_⟩⟩
  intro x hx
  rw [(approx_second n x).deriv,abs_div,abs_of_pos (width_pos n)]
  exact div_le_div_of_nonneg_right (turn_bend26 _) (width_pos n).le

theorem sym_bend13 (n : ℕ) : Bend (sym n) (13/width n) := by
  refine ⟨(sym_bend_small n).first,⟨(sym_bend_small n).second.1,?_⟩⟩
  intro x hx
  rw [(sym_second n x).deriv]
  have hp := width_pos n
  have h1 := (approx_bend26 n).second.2 x hx
  have h2 := (approx_bend26 n).second.2 (1-x) (by constructor <;> linarith [hx.1,hx.2])
  rcases le_total (1/2:ℝ) x with hu|hu
  · rw [approx_curvature_zero_right (by linarith : 1/2-width n/2 ≤ x),zero_add,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
  · rw [approx_curvature_zero_right (by linarith : 1/2-width n/2 ≤ 1-x),add_zero,abs_mul,
      abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    exact (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ)≤1/2)).trans_eq (by ring)
#print axioms approx_bend26
#print axioms sym_bend13
end EHReflect.Resolution.Radius
