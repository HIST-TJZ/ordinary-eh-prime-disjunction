import EHReflect.Almost
import EHReflect.Endpoint

/-! Cancellation at an unmarked coordinate. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

theorem pair_ind {P : Parts → Prop} {t : Parts} (h : 2 ≤ t.length) (hb : inBox t)
    (hp : ∀ y ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (0:ℝ) 1, ∀ l, inBox l → P (y::x::l)) : P t := by
  cases t with
  | nil => simp at h
  | cons y l =>
    cases l with
    | nil => simp at h
    | cons x l =>
      obtain ⟨hy,h'⟩ := List.forall_mem_cons.mp hb
      obtain ⟨hx,hl⟩ := List.forall_mem_cons.mp h'
      exact hp _ hy _ hx _ hl

theorem AllTests.side_test {f : Parts → ℝ} (hf : AllTests f) (n : ℕ) : STest (n+2) (side f) :=
  ((hf (n+3)).branch_test (show 1 < n+2 by omega)).sub ((hf _).mark_test 1)

theorem side_after_int {f : Parts → ℝ} (hf : AllTests f) {t : Parts}
    (h : 2 ≤ t.length) (hb : inBox t) :
    IntervalIntegrable (fun u => |side f (after u t)|) volume 0 (firstVal t) := by
  apply pair_ind h hb
  intro y hy x hx l hl
  simp only [firstVal,List.getD_cons_zero,after_eq]
  obtain ⟨B,_,hB⟩ := (hf.side_test (l.length+1)).bd
  refine interval_bd (C:=B) ?_ ?_ hy.1
  · exact continuous_abs.measurable.comp ((hf.side_test 0).meas.comp
      (mcons measurable_id (mcons measurable_const (mcons (measurable_const.sub measurable_id)
        measurable_const))))
  intro u hu
  rw [abs_abs]
  exact hB _ rfl (((hl.cons ⟨sub_nonneg.mpr hu.2,(sub_le_self _ hu.1).trans hy.2⟩).cons hx).cons
    ⟨hu.1,hu.2.trans hy.2⟩)

theorem side_start {f : Parts → ℝ} {C : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (he : Almost (fun t => |error f t| ≤ C)) :
    AlmostTwo (fun t => |side (error f) t| ≤ 2*C*firstVal t) := by
  intro n
  filter_upwards [first_pair_good n,
    ae_bring (show 1 ≤ n+1 by omega) zero_le_one le_rfl (he.side_bound n)] with t h ht
  have h₁ : side (error f) t = side (error f) (bring 1 t) ∧ secondVal (bring 1 t) = firstVal t := by
    apply pair_ind h.1 h.2.1
    intro y hy x hx l hl
    simp [bring,skipAt,secondVal,firstVal,side_exchange hf hs hy hx hl]
  rwa [h₁.2,← h₁.1] at ht

theorem side_residual {f : Parts → ℝ} {C b : ℝ} (hf : AllTests f) (hs : SymmetricTest f)
    (he : Almost (fun t => |error (error f) t| ≤ C*b)) :
    AlmostTwo (fun t => |cross (side (error f)) t| ≤ 2*(C*secondVal t)*b) := by
  intro n
  filter_upwards [first_pair_good n,he.side_bound n] with t h ht
  have h₁ : side (error (error f)) t = cross (side (error f)) t := by
    apply pair_ind h.1 h.2.1
    intro y hy x hx l hl
    exact side_commute hf.error_all (error_tail hs) hy hx hl
  rw [← h₁]
  exact ht.trans_eq (by ring)

theorem side_recurrence {f : Parts → ℝ} {D : ℝ} {t : Parts}
    (ht : 0 ≤ firstVal t) (h : |cross f t| ≤ D) :
    firstVal t * |f t| ≤ D + ∫ u in (0:ℝ)..firstVal t, |f (after u t)| := by
  have h₀ := intervalIntegral.abs_integral_le_integral_abs (f:=fun u => f (after u t))
    (μ:=volume) ht
  have h₁ : |firstVal t * f t| ≤ |cross f t| + |∫ u in (0:ℝ)..firstVal t, f (after u t)| := by
    unfold cross firstVal
    rw [abs_sub_comm]
    generalize (∫ u in (0:ℝ)..t.getD 0 0, f (after u t)) = a
    generalize t.getD 0 0 * f t = b
    have hh := abs_add_le (b-a) a
    rwa [sub_add_cancel] at hh
  rw [abs_mul,abs_of_nonneg ht] at h₁
  exact h₁.trans (add_le_add h h₀)

#print axioms side_start
#print axioms side_residual
end EHReflect.Moments
