import EHReflect.QuantFace

/-! The cost of an imperfect rank-three zero in one reflected window. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Moments Set

variable {f a : Parts → ℝ} {d : ℝ}

theorem pair_line (h : STest 2 f) :
    IntervalIntegrable (fun x => f [x,1-x]) volume 0 1 := by
  obtain ⟨B,hB,hb⟩ := h.bd
  have he : Measurable (fun x : ℝ => f [x,1-x]) :=
    h.meas.comp (mcons measurable_id (mcons (measurable_const.sub measurable_id) measurable_const))
  apply interval_bd (C:=B) he _ zero_le_one
  intro x hx
  apply hb _ rfl
  simp only [inBox,List.forall_mem_cons,mem_Icc,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨hx,⟨by linarith [hx.2],by linarith [hx.1]⟩⟩

set_option maxHeartbeats 850000 in
theorem pair_patch (h : STest 2 f) (hp : ∀ᵐ l ∂simplex 1 1, 0 ≤ f l)
    (hd : 0 < d) (hu : 2*d ≤ 1) :
    IntervalIntegrable (fun x => f [x,1-x]) volume d (2*d) ∧
    0 ≤ (∫ x in d..2*d, f [x,1-x]) ∧
    (∫ x in d..2*d, f [x,1-x]) ≤ (∫ l, f l ∂simplex 1 1) := by
  have hs : d ≤ 2*d := by linarith
  have hg : IntegrableOn (fun x => f [x,1-x]) (Ioo 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp (pair_line h)).mono_set
      Ioo_subset_Ioc_self
  have hn : 0 ≤ᵐ[volume.restrict (Ioo (0:ℝ) 1)] (fun x => f [x,1-x]) := simplex_pair_ae le_rfl hp
  have hx : Ioo d (2*d) ⊆ Ioo (0:ℝ) 1 := Ioo_subset_Ioo hd.le hu
  have hss : Ioo d (2*d) ≤ᵐ[(volume : Measure ℝ)] Ioo (0:ℝ) 1 :=
    Eventually.of_forall fun _ ht => hx ht
  refine ⟨(pair_line h).mono_set (by
    rw [uIcc_of_le hs,uIcc_of_le zero_le_one]; exact Icc_subset_Icc hd.le hu),?_⟩
  rw [h.rank_two zero_le_one le_rfl,← int_Ioo hs,← int_Ioo zero_le_one]
  exact ⟨integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset hx hn),
    setIntegral_mono_set hg hn hss⟩

theorem branch_positive (hp : Almost (fun t => 0 ≤ a t)) :
    ∀ᵐ t ∂simplex 1 1, 0 ≤ branch 0 a t := by
  filter_upwards [simplex_box 1 (s:=1) le_rfl,
    ae_fork (show 0 ≤ 1 by decide) zero_le_one le_rfl (hp 2)] with t ht h
  rw [branch,intervalIntegral.integral_of_le (ht.2.coord 0).1]
  exact integral_nonneg_of_ae h

theorem branch_patch (ha : AllTests a) (hp : Almost (fun t => 0 ≤ a t))
    (hd : 0 < d) (hu : 2*d ≤ 1) :
    IntervalIntegrable (fun x => branch 0 a [x,1-x]) volume d (2*d) ∧
    IntervalIntegrable (fun x => branch 0 a [1-x,x]) volume d (2*d) ∧
    0 ≤ (∫ x in d..2*d, branch 0 a [x,1-x]) ∧
    (∫ x in d..2*d, branch 0 a [1-x,x]) ≤ (∫ l, a l ∂simplex 2 1) := by
  have hf := (ha 3).branch_test (show 0 < 2 by decide)
  have hn := branch_positive hp
  have h₁ := pair_patch hf hn hd hu
  have hg := hf.rearrange (bring_meas 1) (fun t ht => bring_perm (by omega))
  have h₂ := pair_patch hg (ae_bring le_rfl zero_le_one (le_refl 1) hn) hd hu
  have he := bring_ok (le_refl 1) 1 zero_le_one le_rfl _ hf
  rw [(ha (1+2)).branch_first zero_le_one le_rfl] at he
  exact ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.2.trans_eq he⟩

theorem column_error (ha : AllTests a) (hs : SymmetricTest a) (M : ℝ)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    error (signed M a) [x,1-x] - error (signed M a) [1-x,x] =
      (a [x,1-x]*(1-2*x) - 2*M*(1-2*x)) -
        branch 0 a [x,1-x] + branch 0 a [1-x,x] := by
  have hy : 1-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  have he : inBox [] := by simp [inBox]
  rw [error_signed ha M hx (he.cons hy),error_signed ha M hy (he.cons hx),quad,quad,
    hs [1-x,x] _ (List.Perm.swap x (1-x) [])]
  simp only [firstVal,List.getD_cons_zero,List.length_cons,List.length_nil]
  ring

#print axioms branch_patch
#print axioms column_error
end EHReflect.Resolution
