import EHReflect.WeightTransfer

/-! Size-bias by the last coordinate to remove the extra power of the geometric cutoff. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Geo

theorem lastTensor (M n : ℕ) :
    (∫ t, mark 0 (tensor M) t ∂simplex n 1) ≤ (∫ x, geom M x ∂unitMeasure)^n := by
  have ht := (continuous_STest (tensorCont M) (n+1)).mark_test 0
  have hk := ht.rearrange (bring_meas n) (fun _ he => bring_perm (by omega))
  have h₁ : IntegrableOn (fun l => mark 0 (tensor M) (bring n (finish 1 l))) (before 1) (cube n) :=
    (integrable_map_measure hk.meas.aestronglyMeasurable
      (finish_meas 1).aemeasurable).mp (hk.integrable le_rfl)
  have h₂ := (integrable_indicator_iff (before_meas 1)).mpr h₁
  have h₃ := (continuous_STest (tensorCont M) n).cube_integrable
  rw [← bring_ok (le_refl n) 1 zero_le_one le_rfl _ ht,simplex_int n 1 hk.meas,← tensorCube]
  apply integral_mono_ae h₂ h₃
  filter_upwards [cube_box n,cube_ae n] with t ht' hp
  have hu := (tensorUpper M ht'.2).1
  by_cases hx : t ∈ before 1
  · have hs : t.sum < 1 := hx
    have h₄ := (geomBounds M (show 1-t.sum ∈ Icc (0:ℝ) 1 from
      ⟨sub_nonneg.mpr hs.le,sub_le_self _ hp.2.sum_nn⟩)).2.2
    simp only [indicator_of_mem hx,bring_finish hp.1,topUp,mark,List.getD_cons_zero,
      tensor,List.map_cons,List.prod_cons,← mul_assoc]
    exact mul_le_of_le_one_left hu h₄
  simp only [indicator_of_not_mem hx]
  exact hu

theorem markedProbe (M n : ℕ) :
    (∫ t, probe M t ∂simplex n 1) ≤ ((n:ℝ)+1)*(∫ x, geom M x ∂unitMeasure)^n := by
  have hs : SymmetricTest (tensor M) := fun _ _ he => (he.map _).prod_eq
  have ht := continuous_STest (tensorCont M) (n+1)
  have hv := size_mark hs ht zero_le_one le_rfl
  rw [one_mul] at hv
  apply le_trans _ (mul_le_mul_of_nonneg_left (lastTensor M n) (by positivity))
  rw [← hv]
  apply integral_mono_ae ((continuous_STest (probeCont M) _).integrable le_rfl) (ht.integrable le_rfl)
  filter_upwards [simplex_box n le_rfl] with t hb
  exact (tensorUpper M hb.2).2

#print axioms lastTensor
#print axioms markedProbe
end EHReflect.Resolution.Weighted
