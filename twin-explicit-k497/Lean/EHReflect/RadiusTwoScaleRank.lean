import EHReflect.RadiusTwoScaleColumn
import EHReflect.RadiusTwoScaleUnit
import EHReflect.RadiusEnergy

/-! The additional continuous factor is paid once in each rank. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {D R M n : ℕ} {w : Word} {c : Parts → ℝ} {B : ℝ} {F : ℕ → ℝ} {G : ℝ → ℝ}

theorem radius_int_two (hc : AllTests c) (hR : 0 < R) (M : ℕ) (F : ℕ → ℝ) (hw : w ∈ counts (n+1) D) :
    Integrable (fun t => Grid.column D M F c w t * chance (n+1) D t * radius R t) (simplex n 1) := by
  have ht : STest (n+1) (mon w) := by rw [← (Grid.mem.mp hw).1];exact mon_test w
  have hs : STest (n+1) (Grid.column D M F c w) :=
    (STest.const _ _).mul ((ht.mul (continuous_STest (probeCont M) _)).mul (hc _))
  exact ((hs.mul (chance_test _ _)).mul (continuous_STest (rad_cont hR) _)).integrable le_rfl

theorem radius_rank_two (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hD : 0 < D) (hR : 0<R) (hB : 0 ≤ B) (hG : Continuous G)
    (hg : EqOn G (curve D F) (Icc (0:ℝ) 1)) :
    (∫ t, c t * (tested M G t * radius R t) ∂simplex n 1) ≤
      ((n+1).factorial:ℝ)*B*((2*(D:ℝ)^2)*markedMass (n+1) D F+(R:ℝ)*D*unitMass (n+1) D F) := by
  have h₁ := ((hc (n+1)).mul (continuous_STest ((test_cont hG M).mul (rad_cont hR)) _)).integrable (n:=n) (s:=1) le_rfl
  have h₂ := fun w => radius_int_two (D:=D) (R:=R) (n:=n) (w:=w) hc hR M F
  have h₃ : (∫ t, c t * (tested M G t * radius R t) ∂simplex n 1) ≤
      ∫ t, ∑ w ∈ counts (n+1) D, Grid.column D M F c w t * chance (n+1) D t * radius R t ∂simplex n 1 := by
    apply integral_mono_ae h₁ (integrable_finset_sum _ h₂)
    filter_upwards [hp n,simplex_ae n 1,simplex_box n (s:=1) le_rfl] with t ht ha hb
    rw [← mul_assoc,← sum_mul]
    exact mul_le_mul_of_nonneg_right (paired_point hg M ha.1 ha.2.2 hb.2 ht) (rad_nn t)
  rw [integral_finset_sum _ h₂] at h₃
  have he := sum_le_sum (s:=counts (n+1) D) (fun w hw => column_bound_two hc hp hm hw hD hR hB M F)
  refine (h₃.trans he).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,markedMass,unitMass]
  field_simp
  ring

#print axioms radius_int_two
#print axioms radius_rank_two

end EHReflect.Resolution.Radius
