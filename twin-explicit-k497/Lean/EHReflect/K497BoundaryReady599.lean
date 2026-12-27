import EHReflect.K497BoundaryNorm599
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff
open Short SizedLimit
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
variable {X : ℕ} {a w B : ℝ} {F : ℝ→ℝ}
theorem readyWide599 (h : ShortProfile B 1 w F) (hw : Window X (pre X)) (hz : Sized X 1)
    (ha : 0<a) (hmass : (∑ p∈points X a,(1/(p:ℝ))*pulse X a p)≤151/100) (hslots : ∀ p∈points X a,
      Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600)) :
    (boost X a 1 F).Ready X (B^2) (a+2*w) (3*320) := by
  have hu := boost_ready h hw hz ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hmass (by norm_num : (0:ℝ)≤600)).trans (by norm_num))
  rw [sum_mul]
  exact sum_le_sum fun p hp=>mul_le_mul_of_nonneg_left ((hslots p hp).trans (by split <;> norm_num))
    (mul_nonneg (by positivity) (pulse_nn _ _ _))

theorem markedReadyWide599 (h : ShortProfile B 1 w F) (hb : BandRoom X edge) (hs : Sized X 1)
    (ha : 0<a) (hslots : ∀ p∈points X a,
      Test.norm X ((boost X a 1 F).slot p)≤(if p=1 then 2 else 600)) :
    (Marked.batch X a edge F).Ready X (B^2) (a+2*w) (3*2) := by
  let hw := hb.window
  refine ⟨points_subset X a,sq_nonneg _,?_,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := pulse_coords hw.log_pos ha hp
    refine ⟨B^2,2*w,(tilt_info h hw hs hp).1,?_,add_le_add_right h₂ _⟩
    change |Marked.factorAt edge p*pulse X a p| * _ ≤ _
    rw [abs_of_nonneg (mul_nonneg (Marked.factor_nn _ _) (pulse_nn _ _ _))]
    apply mul_le_of_le_one_left (sq_nonneg _)
    have hf : Marked.factorAt edge p≤1 := by unfold Marked.factorAt;split;exact le_rfl;norm_num [edge]
    exact (mul_le_of_le_one_left (pulse_nn _ _ _) hf).trans h₁
  · exact sum_nonneg fun p hp=>mul_nonneg
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p))
        (mul_nonneg (Marked.factor_nn _ _) (pulse_nn _ _ _))) (tilt_info h hw hs hp).2.1
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha) (by norm_num : (0:ℝ)≤2))
    rw [sum_mul]
    refine sum_le_sum (s:=points X a) ?_
    intro p hp
    have hslot : Marked.factorAt edge p*Test.norm X ((boost X a 1 F).slot p)≤2 := by
      by_cases he : p=1
      · rw [Marked.factorAt,if_pos he,one_mul]
        exact (hslots p hp).trans_eq (by simp [he])
      · rw [Marked.factorAt,if_neg he]
        exact (mul_le_mul_of_nonneg_left (hslots p hp) (sq_nonneg _)).trans (by simp [he];norm_num [edge])
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hslot
      (mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg p)) (pulse_nn X a p)))
    simp only [Marked.batch]
    ring

#print axioms readyWide599
#print axioms markedReadyWide599
end EHReflect.Resolution.K497
