import EHReflect.FixedRows

/-! The two boundary hyperplanes of the switching interval carry no
rank-two mass. All window limits are taken at a fixed positive width. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Moments

theorem pair_boundary (x : ℝ) : ∀ᵐ t ∂simplex 1 1, firstVal t ≠ x := by
  let p := {t | firstVal t = x}
  let f := p.indicator (fun _ => (1:ℝ))
  have hm : MeasurableSet p := firstVal_cont.measurable (measurableSet_singleton x)
  have hf : STest 2 f := (STest.const _ _).indicator hm
  have he : (∫ t, f t ∂simplex 1 1) = 0 := by
    rw [hf.rank_two zero_le_one le_rfl,← int_Ioo zero_le_one]
    apply integral_eq_zero_of_ae
    have h := (countable_singleton x).ae_not_mem (volume.restrict (Ioo 0 1))
    filter_upwards [h] with y hy
    exact indicator_of_not_mem (show [y,1-y] ∉ p from fun he => hy he) _
  have he' : f =ᵐ[simplex 1 1] 0 := (integral_eq_zero_iff_of_nonneg
    (indicator_nonneg (fun _ _ => zero_le_one)) (hf.integrable le_rfl)).mp he
  filter_upwards [he'] with t ht
  intro hx
  exact one_ne_zero ((indicator_of_mem (show t ∈ p from hx) (fun _ => (1:ℝ))).symm.trans ht)

def clipStep (j : ℕ) (y : ℝ) := max 0 (min 1 ((j:ℝ)*y))
def stepDown (j : ℕ) (x : ℝ) (t : Parts) := clipStep j (firstVal t-x)
def stepUp (j : ℕ) (x : ℝ) (t : Parts) := 1-clipStep j (x-firstVal t)
def stepAt (x : ℝ) (t : Parts) : ℝ := if x < firstVal t then 1 else 0

theorem clip_cont (j : ℕ) : Continuous (clipStep j) :=
  continuous_const.max (continuous_const.min (continuous_const.mul continuous_id))

theorem down_cont (j : ℕ) (x : ℝ) : Continuous (stepDown j x) :=
  (clip_cont j).comp (firstVal_cont.sub continuous_const)

theorem up_cont (j : ℕ) (x : ℝ) : Continuous (stepUp j x) :=
  continuous_const.sub ((clip_cont j).comp (continuous_const.sub firstVal_cont))

theorem clip_of_neg {y : ℝ} (hy : y ≤ 0) (j : ℕ) : clipStep j y = 0 :=
  max_eq_left ((min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hy))

theorem clip_of_pos {y : ℝ} (hy : 0 < y) : ∀ᶠ j in atTop, clipStep j y = 1 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (1/y))] with j hj
  rw [clipStep,min_eq_left ((div_le_iff₀ hy).mp hj), max_eq_right zero_le_one]

theorem step_bounds (j : ℕ) (x : ℝ) (t : Parts) :
    0 ≤ stepDown j x t ∧ stepDown j x t ≤ stepAt x t ∧
      stepAt x t ≤ stepUp j x t ∧ stepUp j x t ≤ 1 := by
  have hm (y : ℝ) : 0 ≤ clipStep j y ∧ clipStep j y ≤ 1 :=
    ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
  unfold stepDown stepUp stepAt
  split
  · next h =>
      rw [clip_of_neg (sub_nonpos.mpr h.le),sub_zero]
      exact ⟨(hm _).1,(hm _).2,le_rfl,le_rfl⟩
  · next h =>
      rw [clip_of_neg (sub_nonpos.mpr (le_of_not_gt h))]
      exact ⟨le_rfl,le_rfl,sub_nonneg.mpr (hm _).2,sub_le_self _ (hm _).1⟩

theorem step_limit (x : ℝ) :
    ∀ᵐ t ∂simplex 1 1, ∀ᶠ j in atTop,
      stepDown j x t = stepAt x t ∧ stepUp j x t = stepAt x t := by
  filter_upwards [pair_boundary x] with t ht
  rcases lt_or_gt_of_ne ht with h|h
  · filter_upwards [clip_of_pos (sub_pos.mpr h)] with j hj
    simp only [and_self,stepDown,stepUp,stepAt,if_neg (not_lt.mpr h.le),
      clip_of_neg (sub_nonpos.mpr h.le),hj,sub_self]
  · filter_upwards [clip_of_pos (sub_pos.mpr h)] with j hj
    simp only [and_self,stepDown,stepUp,stepAt,if_pos h,clip_of_neg (sub_nonpos.mpr h.le),hj,sub_zero]

#print axioms pair_boundary
#print axioms step_limit
end EHReflect.Limit
