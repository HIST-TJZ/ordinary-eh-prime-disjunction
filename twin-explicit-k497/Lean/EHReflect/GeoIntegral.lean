import EHReflect.GeoLog

/-! The factorial in the marked weight absorbs every rank of the logarithmic moment series. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

variable {M n : ℕ}

theorem tensorSimplex (M n : ℕ) :
    (∫ t, tensor M t ∂simplex n 1) ≤ (M:ℝ)*(∫ x, geom M x ∂unitMeasure)^n := by
  have ht := continuous_STest (tensorCont M) (n+1)
  have h₁ : IntegrableOn (fun l => tensor M (finish 1 l)) (before 1) (cube n) :=
    (integrable_map_measure ht.meas.aestronglyMeasurable
      (finish_meas 1).aemeasurable).mp (ht.integrable le_rfl)
  have h₂ := (integrable_indicator_iff (before_meas 1)).mpr h₁
  have h₃ := (continuous_STest (tensorCont M) n).cube_integrable
  rw [simplex_int n 1 ht.meas,← tensorCube,← integral_const_mul]
  apply integral_mono_ae h₂ (h₃.const_mul _)
  filter_upwards [cube_box n,cube_ae n] with t ht' hp
  have hu := (tensorUpper M ht'.2).1
  by_cases hx : t ∈ before 1
  · have hs : t.sum < 1 := hx
    have h₄ := (geomBounds M (show 1-t.sum ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr hs.le,sub_le_self _ hp.2.sum_nn⟩)).2.1
    simp only [indicator_of_mem hx,finish,tensor,List.map_append,List.prod_append,
      List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one]
    exact (mul_le_mul_of_nonneg_left h₄ hu).trans_eq (mul_comm _ _)
  simp only [indicator_of_not_mem hx]
  exact mul_nonneg (Nat.cast_nonneg _) hu

theorem probeSimplex (M n : ℕ) :
    (∫ t, probe M t ∂simplex n 1) ≤ (M:ℝ)*(∫ x, geom M x ∂unitMeasure)^n := by
  apply le_trans _ (tensorSimplex M n)
  apply integral_mono_ae ((continuous_STest (probeCont M) _).integrable le_rfl)
    ((continuous_STest (tensorCont M) _).integrable le_rfl)
  filter_upwards [simplex_box n le_rfl] with t ht
  exact (tensorUpper M ht.2).2

theorem scaledMass (hm : 2 ≤ M) (n : ℕ) :
    (∫ t, probe M t ∂simplex n 1) ≤ ((n+1).factorial:ℝ)*(3*(M:ℝ)^2) := by
  let a := ∫ x, geom M x ∂unitMeasure
  have hp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have h₁ := Real.pow_div_factorial_le_exp a (geomNonneg M) n
  have h₂ : Real.exp a ≤ 3*(M:ℝ) := by
    apply (Real.exp_le_exp.mpr (logCost hm)).trans
    rw [Real.exp_add,Real.exp_log hp]
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_one_lt_d9]) hp.le
  have h₃ := (div_le_iff₀ (by positivity : 0 < (n.factorial:ℝ))).mp (h₁.trans h₂)
  have h₄ : (n.factorial:ℝ) ≤ (n+1).factorial := by exact_mod_cast Nat.factorial_le (Nat.le_succ n)
  apply (probeSimplex M n).trans
  refine (mul_le_mul_of_nonneg_left (h₃.trans (mul_le_mul_of_nonneg_left h₄
    (by positivity))) hp.le).trans_eq ?_
  ring

#print axioms tensorSimplex
#print axioms probeSimplex
#print axioms scaledMass

end EHReflect.Resolution.Geo
