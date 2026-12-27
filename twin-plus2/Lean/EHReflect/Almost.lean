import EHReflect.Cross

/-! A conull set stable under almost all successive marked splits. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def Almost (P : Parts → Prop) := ∀ n, ∀ᵐ t ∂simplex n 1, P t
def AlmostTwo (P : Parts → Prop) := ∀ n, ∀ᵐ t ∂simplex (n+1) 1, P t
def firstVal (t : Parts) := t.getD 0 0
def secondVal (t : Parts) := t.getD 1 0

theorem after_simple (u : ℝ) (t : Parts) :
    firstVal (after u t) = u ∧ secondVal (after u t) = secondVal t := by
  cases t with
  | nil => simp [after,firstVal,secondVal,fork,hold,bring,skipAt]
  | cons y l =>
    cases l with
    | nil => simp [after,firstVal,secondVal,fork,hold,bring,skipAt]
    | cons x l => simp [firstVal,secondVal]

theorem AlmostTwo.after_ae {P : Parts → Prop} (h : AlmostTwo P) :
    AlmostTwo (fun t => ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal t)), P (after u t)) := by
  intro n
  have hh : ∀ᵐ t ∂simplex (n+2) 1, P (hold 1 t) :=
    ae_hold (n:=n+1) (P:=P) (show 1 ≤ n+1 by omega) zero_le_one le_rfl (h (n+1))
  exact ae_fork (P:=fun t => P (hold 1 t)) (Nat.zero_le (n+1)) zero_le_one le_rfl hh

def hereditary (P : Parts → Prop) : ℕ → Parts → Prop
  | 0,t => P t
  | n+1,t => ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal t)), hereditary P n (after u t)

theorem AlmostTwo.stable {P : Parts → Prop} (h : AlmostTwo P) :
    ∃ G : Parts → Prop, AlmostTwo G ∧ (∀ t, G t → P t) ∧
    ∀ t, G t → ∀ᵐ u ∂volume.restrict (Ioc 0 (firstVal t)), G (after u t) := by
  have h₁ (n : ℕ) : AlmostTwo (hereditary P n) := by
    induction n with
    | zero => exact h
    | succ n ih => exact ih.after_ae
  refine ⟨fun t => ∀ n, hereditary P n t, fun k => ae_all_iff.mpr (fun n => h₁ n k),
    fun t ht => ht 0, ?_⟩
  intro t ht
  exact ae_all_iff.mpr fun n => ht (n+1)

theorem coord_pos {t : Parts} (ht : posList t) {i : ℕ} (hi : i < t.length) :
    0 < t.getD i 0 := by
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  exact ht _ (List.getElem_mem hi)

theorem first_pair_good : AlmostTwo (fun t => 2 ≤ t.length ∧ inBox t ∧
    0 < firstVal t ∧ 0 < secondVal t) := by
  intro n
  filter_upwards [simplex_ae (n+1) 1,simplex_box (n+1) le_rfl] with t ht hb
  exact ⟨by omega,hb.2, coord_pos ht.2.1 (show 0 < t.length by omega),
    coord_pos ht.2.1 (show 1 < t.length by omega)⟩

theorem integral_limit_ae {u C : ℝ} (hu : 0 ≤ u) {g : ℝ → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioc 0 u), |g x| ≤ C) :
    |∫ x in (0:ℝ)..u, g x| ≤ C*u := by
  rw [← Real.norm_eq_abs]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a:=0) (b:=u) (C:=C) (f:=g) (by
      rw [uIoc_of_le hu,← ae_restrict_iff' measurableSet_Ioc]
      simpa only [Real.norm_eq_abs] using h)
  simpa only [sub_zero,abs_of_nonneg hu] using he

theorem Almost.side_bound {f : Parts → ℝ} {C : ℝ} (h : Almost (fun t => |f t| ≤ C)) :
    AlmostTwo (fun t => |side f t| ≤ 2*C*secondVal t) := by
  intro n
  filter_upwards [h (n+1), first_pair_good n,
    ae_fork (show 1 ≤ n+1 by omega) zero_le_one le_rfl (h (n+2))] with t ht hp ha
  have hh : |branch 1 f t| ≤ C * secondVal t := integral_limit_ae hp.2.2.2.le ha
  have hm : |mark 1 f t| ≤ secondVal t * C := by
    rw [mark,abs_mul,abs_of_pos (show 0 < t.getD 1 0 from hp.2.2.2)]
    exact mul_le_mul_of_nonneg_left ht hp.2.2.2.le
  exact (abs_sub _ _).trans (by linarith only [hh,hm])

#print axioms AlmostTwo.stable
end EHReflect.Moments
