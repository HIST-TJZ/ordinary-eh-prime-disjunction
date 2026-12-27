import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
noncomputable section
namespace EHReflect.K91Mixed
open NormedSpace
open scoped Topology
set_option maxHeartbeats 0

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem norm_exp_bound (x : A) : ‖NormedSpace.exp ℝ x‖≤Real.exp ‖x‖ := by
  have h1 := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) x
  rw [←h1.tsum_eq]
  refine (norm_tsum_le_tsum_norm (NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) x)).trans ?_
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂:=ℝ) ‖x‖
  rw [Real.exp_eq_exp_ℝ,←hs.tsum_eq]
  apply tsum_le_tsum
  · intro n
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)
  · exact NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) x
  · exact hs.summable

theorem exp_algebraMap_real (t : ℝ) :
    NormedSpace.exp ℝ (algebraMap ℝ A t)=algebraMap ℝ A (Real.exp t) := by
  rw [Real.exp_eq_exp_ℝ,NormedSpace.algebraMap_exp_comm]

theorem exp_markov_contraction (U : A) (hU : ‖U‖≤1) (t : ℝ) (ht : 0≤t) :
    ‖NormedSpace.exp ℝ (t • (U-1))‖≤1 := by
  have he : t • (U-1)=t • U + algebraMap ℝ A (-t) := by
    rw [Algebra.algebraMap_eq_smul_one,neg_smul,smul_sub,sub_eq_add_neg]
  rw [he,NormedSpace.exp_add_of_commute (Algebra.commute_algebraMap_right _ _),exp_algebraMap_real]
  refine (norm_mul_le _ _).trans ?_
  have hx : ‖t • U‖≤t := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
    exact mul_le_of_le_one_right ht hU
  have hn : ‖NormedSpace.exp ℝ (t • U)‖≤Real.exp t :=
    (norm_exp_bound _).trans (Real.exp_le_exp.mpr hx)
  have hh : ‖algebraMap ℝ A (Real.exp (-t))‖≤Real.exp (-t) := by
    rw [Algebra.algebraMap_eq_smul_one,norm_smul,norm_one,mul_one,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul hn hh (norm_nonneg _) (Real.exp_nonneg _)).trans_eq
    (by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero])

#print axioms exp_markov_contraction
end EHReflect.K91Mixed
