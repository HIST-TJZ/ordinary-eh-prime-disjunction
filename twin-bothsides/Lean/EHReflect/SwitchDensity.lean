import EHReflect.Completion

/-! Exact passage from rank two in the forward orientation to rank one after switching. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def switchMoment (a : Parts → ℝ) (d : ℝ) := ∫ x in d..2*d, a [x,1-x] * (1-2*x)

variable {a : Parts → ℝ} {M d : ℝ}

theorem rank_three_zero (h : ∀ᵐ t ∂simplex 2 1, a t = 0) :
    ∀ᵐ t ∂simplex 1 1, branch 0 a t = 0 := by
  filter_upwards [ae_fork (show 0 ≤ 1 by decide) zero_le_one le_rfl h,
    simplex_box 1 (s:=1) le_rfl] with t ht hb
  rw [branch,intervalIntegral.integral_of_le (hb.2.coord 0).1]
  exact integral_eq_zero_of_ae ht

theorem rank_two_value (ha : AllTests a) (M : ℝ) (h : ∀ᵐ t ∂simplex 2 1, a t = 0) :
    ∀ᵐ t ∂simplex 1 1, error (signed M a) t = firstVal t*(2*M-a t) := by
  filter_upwards [rank_three_zero h,simplex_box 1 (s:=1) le_rfl] with t ht hb
  cases t with
  | nil => simp at hb
  | cons x l =>
    obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp hb.2
    rw [error_signed ha M hx hl,quad,ht,hb.1]
    ring

theorem pair_value (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    (h : ∀ᵐ t ∂simplex 2 1, a t = 0) :
    ∀ᵐ x ∂unitMeasure, error (signed M a) [x,1-x] - error (signed M a) [1-x,x] =
      a [x,1-x]*(1-2*x) - 2*M*(1-2*x) := by
  have h₁ := rank_two_value ha M h
  filter_upwards [simplex_pair_ae le_rfl h₁,
    simplex_pair_ae le_rfl (ae_bring (le_refl 1) zero_le_one le_rfl h₁)] with x hx hy
  have hy' : error (signed M a) [1-x,x] = (1-x)*(2*M-a [1-x,x]) := hy
  rw [hx,hy',hs [1-x,x] _ (List.Perm.swap x (1-x) [])]
  simp only [firstVal,List.getD_cons_zero]
  ring

theorem switchMoment_int (ha : AllTests a) (hd : 0 < d) (hd' : 2*d ≤ 1) :
    IntervalIntegrable (fun x => a [x,1-x]*(1-2*x)) volume d (2*d) := by
  obtain ⟨B,hB,h⟩ := (ha 2).bd
  have h₀ : Measurable (fun x : ℝ => a [x,1-x]) :=
    (ha 2).meas.comp (mcons measurable_id (mcons (measurable_const.sub measurable_id) measurable_const))
  apply interval_bd (C:=B) (h₀.mul (measurable_const.sub (measurable_const.mul measurable_id))) _
    (by linarith)
  intro x hx
  have hb : inBox [x,1-x] := by
    simp only [inBox,List.forall_mem_cons,mem_Icc,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩
  simp only [id_eq,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr ⟨by linarith [hx.2],by linarith [hx.1]⟩)).trans
    (h _ rfl hb)

theorem exact_switch_density (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    (h : ∀ᵐ t ∂simplex 2 1, a t = 0) (hd : 0 < d) (hd' : 2*d ≤ 1) :
    (∫ x in d..2*d, error (signed M a) [x,1-x] - error (signed M a) [1-x,x]) =
      switchMoment a d - 2*M*switchWindow d := by
  have h₀ : IntervalIntegrable (fun x : ℝ => 2*M*(1-2*x)) volume d (2*d) :=
    (continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id'))).intervalIntegrable _ _
  rw [switchMoment,← switchWindow_eq,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub (switchMoment_int ha hd hd') h₀,
    ← int_Ioo (by linarith : d ≤ 2*d),← int_Ioo (by linarith : d ≤ 2*d)]
  exact integral_congr_ae (ae_restrict_of_ae_restrict_of_subset
    (Ioo_subset_Ioo hd.le hd') (pair_value ha hs M h))

#print axioms exact_switch_density
end EHReflect.Moments
