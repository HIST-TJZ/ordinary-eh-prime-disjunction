import EHReflect.OccupiedBound

/-! The auxiliary geometric test consumes no moment degree after both count vectors are recorded. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Finset Moments Grid Geo Limit Filter Set MeasureTheory

variable {D M n : ℕ} {w : Word} {c : Parts → ℝ} {B : ℝ} {F : ℕ → ℝ} {G : ℝ → ℝ}

theorem paired_int (hc : AllTests c) (M : ℕ) (F : ℕ → ℝ) (hw : w ∈ counts (n+1) D) :
    Integrable (fun t => Grid.column D M F c w t * chance (n+1) D t) (simplex n 1) := by
  have ht : STest (n+1) (mon w) := by rw [← (Grid.mem.mp hw).1];exact mon_test w
  have hs : STest (n+1) (Grid.column D M F c w) :=
    (STest.const _ _).mul ((ht.mul (continuous_STest (probeCont M) _)).mul (hc _))
  exact (hs.mul (chance_test _ _)).integrable le_rfl

theorem paired_point (hg : EqOn G (curve D F) (Icc (0:ℝ) 1)) (M : ℕ)
    {t : Parts} (hl : t.length = n+1) (hs : t.sum=1) (hb : inBox t) (hc : 0 ≤ c t) :
    c t * tested M G t ≤ ∑ w ∈ counts (n+1) D, Grid.column D M F c w t * chance (n+1) D t := by
  have hh : Q G t = Q (curve D F) t := diff_agree hg hb 0 le_rfl (by linarith only [hs])
  have hj := payment D F hs hb
  rw [hl,← hh] at hj
  rw [tested,← mul_assoc]
  refine (mul_le_mul_of_nonneg_left hj (mul_nonneg hc (tensor_pay M hb).1)).trans_eq ?_
  rw [← mul_assoc,mul_sum,sum_mul]
  apply sum_congr rfl
  intro w _
  unfold basis Grid.column
  ring

theorem paired_rank (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hD : 0 < D) (hB : 0 ≤ B) (hG : Continuous G)
    (hg : EqOn G (curve D F) (Icc (0:ℝ) 1)) :
    (∫ t, c t * tested M G t ∂simplex n 1) ≤
      ((n+1).factorial:ℝ)*(B*(D*mass (n+1) D F)) := by
  have h₁ := ((hc (n+1)).mul (continuous_STest (test_cont hG M) _)).integrable (n:=n) (s:=1) le_rfl
  have h₂ := fun w => paired_int (D:=D) (n:=n) (w:=w) hc M F
  have h₃ : (∫ t, c t * tested M G t ∂simplex n 1) ≤
      ∫ t, ∑ w ∈ counts (n+1) D, Grid.column D M F c w t * chance (n+1) D t ∂simplex n 1 := by
    apply integral_mono_ae h₁ (integrable_finset_sum _ h₂)
    filter_upwards [hp n,simplex_ae n 1,simplex_box n (s:=1) le_rfl] with t ht ha hb
    exact paired_point hg M ha.1 ha.2.2 hb.2 ht
  rw [integral_finset_sum _ h₂] at h₃
  have he := sum_le_sum (s:=counts (n+1) D) (fun w hw => occupied_cost hc hp hm hw hD hB M F)
  refine (h₃.trans he).trans_eq ?_
  rw [← mul_sum,← mul_sum,mass]
  field_simp

#print axioms paired_int
#print axioms paired_point
#print axioms paired_rank

end EHReflect.Resolution.Occupied
