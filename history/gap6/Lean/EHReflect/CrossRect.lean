import EHReflect.MomentSource
import EHReflect.SimplexAE

/-! Signed split differences of two disjoint variables commute. -/
noncomputable section
namespace EHReflect
open MeasureTheory Filter Set

theorem rect_int {a b : ℝ} {f : ℝ → ℝ → ℝ} {C : ℝ}
    (hf : Measurable (Function.uncurry f))
    (hb : ∀ x ∈ Icc (0:ℝ) a, ∀ y ∈ Icc (0:ℝ) b, |f x y| ≤ C) :
    Integrable (Function.uncurry f) ((boxMeasure a).prod (boxMeasure b)) := by
  unfold boxMeasure
  apply (integrable_const C).mono' hf.aestronglyMeasurable
  have hx : ∀ᵐ p ∂(boxMeasure a).prod (boxMeasure b), p.1 ∈ Icc (0:ℝ) a :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  have hy : ∀ᵐ p ∂(boxMeasure a).prod (boxMeasure b), p.2 ∈ Icc (0:ℝ) b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hx,hy] with p h₁ h₂
  rw [Real.norm_eq_abs]
  exact hb _ h₁ _ h₂

theorem rect_swap {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {f : ℝ → ℝ → ℝ}
    (hi : Integrable (Function.uncurry f) ((boxMeasure a).prod (boxMeasure b))) :
    (∫ x in (0:ℝ)..a, ∫ y in (0:ℝ)..b, f x y) =
    ∫ y in (0:ℝ)..b, ∫ x in (0:ℝ)..a, f x y := by
  simp_rw [← int_Icc ha,← int_Icc hb]
  exact integral_integral_swap hi

theorem rect_commute {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (f : ℝ → ℝ → ℝ)
    (g h : ℝ → ℝ) (c : ℝ)
    (hi : Integrable (Function.uncurry f) ((boxMeasure a).prod (boxMeasure b)))
    (hg : IntervalIntegrable g volume 0 a) (hh : IntervalIntegrable h volume 0 b) :
    (∫ x in (0:ℝ)..a, ((∫ y in (0:ℝ)..b, f x y) - b * g x)) -
      a * ((∫ y in (0:ℝ)..b, h y) - b*c) =
    (∫ y in (0:ℝ)..b, ((∫ x in (0:ℝ)..a, f x y) - a * h y)) -
      b * ((∫ x in (0:ℝ)..a, g x) - a*c) := by
  unfold boxMeasure at hi
  have h₁ : IntervalIntegrable (fun x => ∫ y in (0:ℝ)..b, f x y) volume 0 a := by
    simp_rw [← int_Icc hb]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le ha]
    exact hi.integral_prod_left
  have h₂ : IntervalIntegrable (fun y => ∫ x in (0:ℝ)..a, f x y) volume 0 b := by
    simp_rw [← int_Icc ha]
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hb]
    exact hi.integral_prod_right
  rw [intervalIntegral.integral_sub h₁ (hg.const_mul _),intervalIntegral.integral_sub h₂ (hh.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,rect_swap ha hb hi]
  ring

namespace Moments
def TailSym (f : Parts → ℝ) := ∀ x, SymmetricTest (fun l => f (x::l))

theorem error_tail {f : Parts → ℝ} (hs : SymmetricTest f) : TailSym (error f) := by
  intro x l k h
  simp only [error,defect,branch_zero,mark,List.getD_cons_zero]
  rw [hs _ _ (h.cons x)]
  congr 1
  exact intervalIntegral.integral_congr fun t _ => hs _ _ ((h.cons (x-t)).cons t)

theorem AllTests.slice_test {f : Parts → ℝ} (hf : AllTests f) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    {l : Parts} (hl : inBox l) : IntervalIntegrable (fun u => f (u::(a-u)::l)) volume 0 a := by
  have h := (hf (l.length+2)).fork_int (show 0 ≤ l.length from Nat.zero_le _) (t:=a::l)
    rfl (hl.cons ha)
  simpa only [List.getD_cons_zero,fork_zero] using h

theorem inBox.two {x y : ℝ} {t : Parts} (h : inBox t)
    (hx : x ∈ Icc (0:ℝ) y) (hy : y ∈ Icc (0:ℝ) 1) : inBox (x::(y-x)::t) :=
  (h.cons ⟨sub_nonneg.mpr hx.2,(sub_le_self _ hx.1).trans hy.2⟩).cons ⟨hx.1,hx.2.trans hy.2⟩

theorem pair_perm (x y z : ℝ) (l : Parts) :
    (x::y::z::l).Perm (z::x::y::l) :=
  ((List.Perm.swap _ _ _).cons x).trans (List.Perm.swap _ _ _)

def side (f : Parts → ℝ) := defect 1 f

theorem side_eq (f : Parts → ℝ) (y x : ℝ) (l : Parts) :
    side f (y::x::l) = (∫ t in (0:ℝ)..x, f (y::t::(x-t)::l))-x*f (y::x::l) := by
  simp only [side,defect,branch_cons,branch_zero,mark,List.getD_cons_succ,List.getD_cons_zero]

theorem error_eq (f : Parts → ℝ) (y : ℝ) (l : Parts) :
    error f (y::l) = (∫ t in (0:ℝ)..y, f (t::(y-t)::l)) - y * f (y::l) := by
  simp only [error,defect,branch_zero,mark,List.getD_cons_zero]

#print axioms rect_commute
end Moments
end EHReflect
