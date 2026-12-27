import EHReflect.Rotate
import EHReflect.MergeHead

/-! Transfer of exceptional sets through arbitrary splits. No measurability
assumption on the target predicate is needed. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set Filter

theorem null_witness {μ : Measure Parts} {p : Parts → Prop} (h : ∀ᵐ t ∂μ, p t) :
    ∃ f : Parts → ℝ, (∀ k, STest k f) ∧ (∀ t, 0 ≤ f t) ∧
      (∀ t, f t = 0 → p t) ∧ ∫ t, f t ∂μ = 0 := by
  obtain ⟨A,ha,hm,hA⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  let f := A.indicator (fun _ : Parts => (1:ℝ))
  refine ⟨f,fun k => ⟨measurable_const.indicator hm,1,zero_le_one,?_⟩,?_,?_,?_⟩
  · intro t _ _
    by_cases ht : t ∈ A <;> simp [f,ht]
  · intro t
    by_cases ht : t ∈ A <;> simp [f,ht]
  · intro t ht
    by_contra hh
    have ht' : t ∈ A := ha hh
    simp [f,ht'] at ht
  · rw [show f = _ from rfl,integral_indicator hm,Measure.restrict_eq_zero.mpr hA,integral_zero_measure]

theorem rotateOK.ae {n : ℕ} {g : Parts → Parts} (h : rotateOK n g) (hg : Measurable g)
    (hp : ∀ t, t.length = n+1 → (g t).Perm t) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex n s, P t) : ∀ᵐ t ∂simplex n s, P (g t) := by
  obtain ⟨f,hf,hn,hz,hi⟩ := null_witness hP
  have he := (h s hs hs' f (hf _)).trans hi
  have ha := (integral_eq_zero_iff_of_nonneg (fun t => hn (g t))
    (((hf _).rearrange hg hp).integrable hs')).mp he
  filter_upwards [ha] with t ht
  exact hz _ ht

theorem ae_bring {n i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex n s, P t) :
    ∀ᵐ t ∂simplex n s, P (bring i t) :=
  (bring_ok hi).ae (bring_meas _) (fun t ht => bring_perm (by omega)) hs hs' hP

theorem ae_hold {n i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex (n+1) s, P t) :
    ∀ᵐ t ∂simplex (n+1) s, P (hold i t) :=
  (hold_ok hi).ae (hold_meas _) (fun t ht => hold_perm (by omega)) hs hs' hP

theorem STest.fork_int {f : Parts → ℝ} {n i : ℕ} {t : Parts} (hf : STest (n+2) f)
    (hi : i ≤ n) (ht : t.length = n+1) (hb : inBox t) :
    IntervalIntegrable (fun x => f (fork i x t)) volume 0 (t.getD i 0) := by
  obtain ⟨B,_,hh⟩ := hf.bd
  apply interval_bd (C:=B) (hf.meas.comp (fork_meas i measurable_id measurable_const)) _ (hb.coord i).1
  intro x hx
  obtain ⟨he,hb'⟩ := fork_box (show i < t.length by omega) hb hx
  exact hh (fork i x t) (by omega) hb'

theorem ae_fork {n i : ℕ} (hi : i ≤ n) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex (n+1) s, P t) :
    ∀ᵐ t ∂simplex n s, ∀ᵐ x ∂volume.restrict (Ioc 0 (t.getD i 0)), P (fork i x t) := by
  obtain ⟨f,hf,hn,hz,hint⟩ := null_witness hP
  have he := ((hf (n+2)).branch_eq hi hs hs').trans hint
  have hp : 0 ≤ᵐ[simplex n s] branch i f := by
    filter_upwards [simplex_box n hs'] with t ht
    exact intervalIntegral.integral_nonneg (ht.2.coord i).1 (fun x _ => hn _)
  have ha := (integral_eq_zero_iff_of_nonneg_ae hp
    (((hf (n+2)).branch_test (show i < n+1 by omega)).integrable hs')).mp he
  filter_upwards [ha,simplex_box n hs'] with t ht hl
  have ht' : branch i f t = 0 := ht
  rw [branch,intervalIntegral.integral_of_le (hl.2.coord i).1] at ht'
  have hz' := (integral_eq_zero_iff_of_nonneg (fun x => hn (fork i x t))
    (((hf _).fork_int hi hl.1 hl.2).1)).mp ht'
  filter_upwards [hz'] with x hx
  exact hz _ hx

#print axioms ae_fork
end EHReflect
