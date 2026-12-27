import EHReflect.K91ExpMoment
noncomputable section
namespace EHReflect.Resolution.K91
open Finset MeasureTheory Set
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
def polyEval (p : List ℚ) (x : ℝ) : ℝ := ∑ k∈range p.length,(p.getD k 0:ℝ)*x^k

theorem pSumRange {A : Type*} [AddCommMonoid A] (n : ℕ) (g : ℕ→A) :
    ((List.range n).map g).sum=∑ k∈range n,g k := by
  rw [←List.sum_toFinset g (List.nodup_range)]
  have h : (List.range n).toFinset=Finset.range n := by ext i;simp
  rw [h]

theorem epA_real (p : List ℚ) (q : ℚ) :
    (epA p q:ℝ)=∑ k∈range p.length,(p.getD k 0:ℝ)*momA (q:ℝ) k := by
  unfold epA
  rw [pSumRange]
  push_cast
  apply sum_congr rfl
  intro i hi
  unfold momA
  ring

theorem epB_real (p : List ℚ) (q : ℚ) :
    (epB p q:ℝ)=∑ k∈range p.length,(p.getD k 0:ℝ)*momB (q:ℝ) k := by
  unfold epB
  rw [pSumRange]
  push_cast
  apply sum_congr rfl
  intro i hi
  unfold momB momA
  rw [expSum_real]
  ring

theorem poly_cont (p : List ℚ) : Continuous (polyEval p) := by
  unfold polyEval
  exact continuous_finset_sum _ fun i _=>continuous_const.mul (continuous_id.pow i)

theorem exp_poly_exact (p : List ℚ) {q : ℚ} (hq : 0<q) :
    (∫ x in (0:ℝ)..1,polyEval p x*Real.exp (-(q:ℝ)*x))=
      (epA p q:ℝ)-Real.exp (-(q:ℝ))*(epB p q:ℝ) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  unfold polyEval
  simp_rw [sum_mul,mul_assoc]
  rw [intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul,exp_moment_formula hqR]
    rw [epA_real,epB_real,mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    ring
  · intro i hi
    exact (continuous_const.mul ((continuous_id.pow i).mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _

theorem exp_poly_upper2 (p : List ℚ) {q : ℚ} (hq : 0<q) (hq' : q≤101) :
    (∫ x in (0:ℝ)..1,polyEval p x*Real.exp (-(q:ℝ)*x))≤(epUpper2 p q:ℝ) := by
  rw [exp_poly_exact p hq]
  obtain ⟨hl,hu⟩ := eneg_bounds2 hq.le hq'
  unfold epUpper2
  by_cases h : 0≤epB p q
  · rw [if_pos h]
    push_cast
    have h' : 0≤(epB p q:ℝ) := by exact_mod_cast h
    have he := mul_le_mul_of_nonneg_right hl h'
    linarith only [he]
  · rw [if_neg h]
    push_cast
    have h' : (epB p q:ℝ)≤0 := by exact_mod_cast (le_of_not_ge h)
    have he := mul_le_mul_of_nonpos_right hu h'
    linarith only [he]

#print axioms exp_poly_exact
#print axioms exp_poly_upper2
end EHReflect.Resolution.K91
