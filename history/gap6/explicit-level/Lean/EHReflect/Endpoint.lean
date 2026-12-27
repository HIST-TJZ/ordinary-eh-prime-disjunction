import EHReflect.Volterra
import Mathlib.Tactic.LinearCombination

/-! Quantitative endpoint estimates with a moving but fixed positive lower cutoff. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

theorem cut_tree_bound {ι : Type*} (valid : ι → Prop) (s F : ι → ℝ) (next : ι → ℝ → ι)
    {a P Q M N : ℝ} (ha : 0 < a) (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hstart : ∀ i, valid i → a ≤ s i → F i ≤ M * s i)
    (hsmall : ∀ i, valid i → s i ≤ a → F i ≤ N)
    (hchild : ∀ i, valid i → a ≤ s i → ∀ᵐ t ∂volume.restrict (Ioc 0 (s i)),
      valid (next i t) ∧ s (next i t) = t)
    (hi : ∀ i, valid i → a ≤ s i → IntervalIntegrable (fun t => F (next i t)) volume 0 (s i))
    (hrec : ∀ i, valid i → a ≤ s i → s i * F i ≤ P + Q*√(s i) +
      ∫ t in (0:ℝ)..s i, F (next i t)) :
    ∀ i, valid i → F i ≤ N + P/a + 2*Q/√a := by
  let ok := fun i => valid i ∧ a ≤ s i
  have high (i : ι) (hok : ok i) :
      IntervalIntegrable (fun t => F (next i t)) volume a (s i) := by
    apply (hi i hok.1 hok.2).mono_set
    rw [uIcc_of_le hok.2,uIcc_of_le (ha.le.trans hok.2)]
    exact Icc_subset_Icc ha.le le_rfl
  have kids : ∀ i, ok i → ∀ᵐ t ∂volume.restrict (Ioc a (s i)),
      ok (next i t) ∧ s (next i t) = t := by
    intro i hv
    have hp := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc ha.le le_rfl : Ioc a (s i) ⊆ Ioc 0 (s i))
      (hchild i hv.1 hv.2)
    filter_upwards [hp, ae_restrict_mem (measurableSet_Ioc (a:=a) (b:=s i))] with t ht ht'
    exact ⟨⟨ht.1,ht.2.symm ▸ ht'.1.le⟩, ht.2⟩
  have rec : ∀ i, ok i → s i * F i ≤ P + a*N + Q*√(s i) +
      ∫ t in a..s i, F (next i t) := by
    intro i hv
    have low : IntervalIntegrable (fun t => F (next i t)) volume 0 a := by
      apply (hi i hv.1 hv.2).mono_set
      rw [uIcc_of_le ha.le, uIcc_of_le (ha.le.trans hv.2)]
      exact Icc_subset_Icc le_rfl hv.2
    have hp := ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Ioc le_rfl hv.2 : Ioc 0 a ⊆ Ioc 0 (s i))
      (hchild i hv.1 hv.2)
    have hlow := integral_comparison_ae ha.le low (intervalIntegral.intervalIntegrable_const N)
      (by
        filter_upwards [hp, ae_restrict_mem (measurableSet_Ioc (a:=(0:ℝ)) (b:=a))] with t ht ht'
        exact hsmall (next i t) ht.1 (ht.2.trans_le ht'.2))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hlow
    have h := hrec i hv.1 hv.2
    rw [← intervalIntegral.integral_add_adjacent_intervals low (high i hv)] at h
    linarith only [h,hlow]
  have hall := tree_comparison ok s F next ha (show 0 ≤ P+a*N by positivity) hQ hM
    (fun _ h => h.2) (fun i h => hstart i h.1 h.2) kids high rec
  intro i hv
  rcases le_total a (s i) with hs | hs
  · refine (hall i ⟨hv,hs⟩).trans ((barrier_bounds ha hs (by positivity) hQ).2.trans ?_)
    unfold cap
    rw [add_div, mul_div_cancel_left₀ N ha.ne']
    exact le_of_eq (by ring)
  · exact (hsmall i hv hs).trans (by
      have hu : 0 ≤ P/a := by positivity
      have ht : 0 ≤ 2*Q/√a := by positivity
      linarith)

/-- At a fixed unmarked size x, the commutator gives R ≤ 2C s/x.
The residual in the uniform split identity costs at most 2Cb before dividing by s. -/
theorem transfer_at_unmarked {ι : Type*} (valid : ι → Prop) (s R : ι → ℝ) (next : ι → ℝ → ι)
    {x b C : ℝ} (hx : 0 < x) (hb : 0 < b) (hC : 0 ≤ C)
    (hstart : ∀ i, valid i → R i ≤ 2*C*s i/x)
    (hchild : ∀ i, valid i → ∀ᵐ t ∂volume.restrict (Ioc 0 (s i)),
      valid (next i t) ∧ s (next i t) = t)
    (hi : ∀ i, valid i → IntervalIntegrable (fun t => R (next i t)) volume 0 (s i))
    (hrec : ∀ i, valid i → s i * R i ≤ 2*C*b +
      ∫ t in (0:ℝ)..s i, R (next i t)) :
    ∀ i, valid i → R i ≤ 4*C*√(b/x) := by
  let a := √(b*x)
  have ha : 0 < a := by unfold a; positivity
  have h := cut_tree_bound valid s R next ha (show 0 ≤ 2*C*b by positivity) le_rfl
    (show 0 ≤ 2*C/x by positivity) (show 0 ≤ 2*C*a/x by positivity)
    (by
      intro i hv _
      convert hstart i hv using 1
      ring)
    (by
      intro i hv hs
      exact (hstart i hv).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs (by positivity)) hx.le))
    (fun i hv _ => hchild i hv) (fun i hv _ => hi i hv)
    (by intro i hv _; simpa using hrec i hv)
  intro i hv
  apply (h i hv).trans
  simp only [mul_zero,zero_div, add_zero]
  have hx' := (Real.sqrt_pos.mpr hx).ne'
  have hb' := (Real.sqrt_pos.mpr hb).ne'
  unfold a
  rw [Real.sqrt_mul hb.le, Real.sqrt_div hb.le]
  apply le_of_eq
  field_simp
  linear_combination 2*C*√x*(√b)^2 * Real.sq_sqrt hx.le -
    2*C*√x*x * Real.sq_sqrt hb.le

/-- The outer inequality in residual coordinate s = total - 2d.
The extra interval [d,2d] has contributed at most d*w to P. -/
theorem endpoint_band_bound {ι : Type*} (valid : ι → Prop) (s M : ι → ℝ) (next : ι → ℝ → ι)
    {d b C w L : ℝ} (hd : 0 < d) (hb : 0 < b) (hC : 0 ≤ C) (hw : 0 ≤ w) (hL : 0 ≤ L)
    (hstart : ∀ i, valid i → M i ≤ L)
    (hsmall : ∀ i, valid i → s i ≤ 2*d → M i ≤ w)
    (hchild : ∀ i, valid i → 2*d ≤ s i → ∀ᵐ t ∂volume.restrict (Ioc 0 (s i)),
      valid (next i t) ∧ s (next i t) = t)
    (hi : ∀ i, valid i → 2*d ≤ s i → IntervalIntegrable (fun t => M (next i t)) volume 0 (s i))
    (hrec : ∀ i, valid i → 2*d ≤ s i → s i * M i ≤ d*w + C*√b*√(s i) +
      ∫ t in (0:ℝ)..s i, M (next i t)) :
    ∀ i, valid i → M i ≤ 3*w/2 + 2*(C*√b)/√(2*d) := by
  have hs : ∀ i, valid i → 2*d ≤ s i → M i ≤ (L/(2*d))*s i := by
    intro i hv h
    apply (hstart i hv).trans
    calc
      L = L/(2*d)*(2*d) := (div_mul_cancel₀ _ (by positivity : 2*d ≠ 0)).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)
  have ht := cut_tree_bound valid s M next (by positivity : 0 < 2*d)
    (show 0 ≤ d*w by positivity) (show 0 ≤ C*√b by positivity) (by positivity : 0 ≤ L/(2*d))
    hw hs hsmall hchild hi hrec
  intro i hv
  convert ht i hv using 1
  congr 1
  field_simp
  ring

#print axioms transfer_at_unmarked
#print axioms endpoint_band_bound
end EHReflect
