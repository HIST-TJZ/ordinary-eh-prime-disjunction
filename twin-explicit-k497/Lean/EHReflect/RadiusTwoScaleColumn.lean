import EHReflect.RadiusTwoScaleRadial

/-! Pay one count vector after the geometric test has canceled one copy of each coordinate. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {w : Word} {D R n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem column_bound_two (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hw : w ∈ counts (n+1) D) (hD : 0 < D) (hR : 0<R) (hB : 0 ≤ B) (M : ℕ) (F : ℕ → ℝ) :
    (∫ t, Grid.column D M F c w t * chance (n+1) D t * radius R t ∂simplex n 1) ≤
      B*((2*(D:ℝ)^2)*(reciprocal w * Grid.sq F w)+(R:ℝ)*D*((w.count 1:ℝ)*Grid.sq F w)) := by
  by_cases hz : 0 ∈ w
  · simp [Grid.sq,Grid.column,fd_null w F hz]
  obtain ⟨u,rfl⟩ := Grid.lower hz
  obtain ⟨hl,hg⟩ := Grid.mem.mp hw
  rw [higher_len] at hl
  rw [higher_sum] at hg
  have hi : STest (n+1) (mon u) := by rw [← hl];exact mon_test _
  have hj : STest (n+1) (mon (higher u)) := by rw [← hl,← higher_len u];exact mon_test _
  have hr := continuous_STest (rad_cont hR) (n+1)
  have he : ((higher u).prod:ℝ)*(∫ t, (mon (higher u) t * probe M t * c t) *
        chance (n+1) D t * radius R t ∂simplex n 1) ≤
      ∫ t, mon u t * radius R t * chance (n+1) D t * c t ∂simplex n 1 := by
    rw [← integral_const_mul]
    apply integral_mono_ae
      ((((((hj.mul (continuous_STest (probeCont M) _)).mul (hc _)).mul (chance_test _ _)).mul hr).integrable
        le_rfl).const_mul _)
      ((((hi.mul hr).mul (chance_test _ _)).mul (hc _)).integrable le_rfl)
    filter_upwards [simplex_box n (s:=1) le_rfl,hp n] with t ht ht'
    have ho := mul_le_mul_of_nonneg_right (Grid.lowered M _ ht.2 (ht.1.trans hl.symm)) ht'
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ho (chance_nn ht.2 (n+1) D)) (rad_nn t)).trans_eq (by ring))
  have hh := (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D.factorial)).trans
    (radial_compare_two hc hp hm hD hR hl hg hB)
  have aux : ∀ u : Word, (higher u).count 1 = u.count 0 := by
    intro w
    induction w with
    | nil => simp [higher]
    | cons a w ih =>
      change ((a+1)::higher w).count 1 = (a::w).count 0
      simp only [List.count_cons,beq_iff_eq,ih]
      simp [show (a+1=1) ↔ a=0 by omega]
  have hcount := aux u
  rw [hcount]
  simp only [Grid.column,mul_assoc ((D.factorial:ℝ)*(fd (higher u) F)^2),integral_const_mul]
  rw [Grid.sq]
  apply le_of_mul_le_mul_right _ (higher_prod u)
  refine (le_of_eq ?_).trans ((mul_le_mul_of_nonneg_left hh (sq_nonneg (fd (higher u) F))).trans_eq ?_)
  · ring
  · have hP := (higher_prod u).ne'
    generalize heq : ((higher u).prod:ℝ)=P at hP ⊢
    field_simp [hP]
    ring

#print axioms column_bound_two

end EHReflect.Resolution.Radius
