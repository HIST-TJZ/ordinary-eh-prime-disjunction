import EHReflect.SimplexAE

/-! Disintegrate by the last part. This preserves the marked parts at the front. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

def cycleParts (t : Parts) := t.tail ++ [t.getD 0 0]

theorem cycle_meas : Measurable cycleParts :=
  mappend tail_meas (mcons (coord_meas 0) measurable_const)

theorem cycle_perm {t : Parts} (hp : 0 < t.length) : (cycleParts t).Perm t := by
  cases t with
  | nil => simp at hp
  | cons x l =>
    simp only [cycleParts,List.tail_cons,List.getD_cons_zero]
    exact List.perm_append_comm

theorem bring_last {t : Parts} {n : ℕ} (h : t.length = n+1) :
    cycleParts (bring n t) = t := by
  have he (k : ℕ) (l : Parts) (hl : l.length = k+1) :
      skipAt k l ++ [l.getD k 0] = l := by
    induction k generalizing l with
    | zero =>
      cases l with
      | nil => simp at hl
      | cons x l =>
        have h0 : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
        simp [h0,skipAt]
    | succ k ih =>
      cases l with
      | nil => simp at hl
      | cons x l =>
        simp only [skip_next,List.cons_append,List.getD_cons_succ,ih l (by simpa using hl)]
  exact he n t h

theorem cycle_ok (n : ℕ) : rotateOK n cycleParts := by
  intro s hs hs' f hf
  rw [← bring_ok (le_refl n) s hs hs' _ (hf.rearrange cycle_meas (fun t ht => cycle_perm (by omega)))]
  apply integral_congr_ae
  filter_upwards [simplex_ae n s] with t ht
  rw [bring_last ht.1]

theorem ae_cycle {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex n s, P t) :
    ∀ᵐ t ∂simplex n s, P (cycleParts t) :=
  (cycle_ok n).ae cycle_meas (fun t ht => cycle_perm (by omega)) hs hs' hP

theorem simplex_first_ae {n : ℕ} {s : ℝ} {P : Parts → Prop}
    (hP : ∀ᵐ t ∂simplex (n+1) s, P t) :
    ∀ᵐ x ∂unitMeasure, ∀ᵐ t ∂simplex n (s-x), P (x::t) := by
  obtain ⟨A,ha,hm,hA⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hp : ∀ᵐ t ∂simplex (n+1) s, t ∉ A := compl_mem_ae_iff.mpr hA
  have hs := (simplex_ae_split (p:=fun t => t ∉ A) hm.compl).mp hp
  filter_upwards [hs] with x hx
  filter_upwards [hx] with t ht
  exact by_contradiction fun h => ht (ha h)

theorem simplex_last_ae {n : ℕ} {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    {P : Parts → Prop} (hP : ∀ᵐ t ∂simplex (n+1) s, P t) :
    ∀ᵐ x ∂unitMeasure, ∀ᵐ t ∂simplex n (s-x), P (t++[x]) := by
  have he := simplex_first_ae (P:=fun t => P (cycleParts t)) (ae_cycle hs hs' hP)
  simpa only [cycleParts,List.tail_cons,List.getD_cons_zero] using he

#print axioms simplex_last_ae
end EHReflect
