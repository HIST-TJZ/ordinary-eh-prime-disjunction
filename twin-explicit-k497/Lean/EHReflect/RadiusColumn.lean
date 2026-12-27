import EHReflect.RadiusRadial

/-! Pay one count vector after the geometric test has canceled one copy of each coordinate. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {w : Word} {D n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem column_bound (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hw : w ∈ counts (n+1) D) (hD : 0 < D) (hB : 0 ≤ B) (M : ℕ) (F : ℕ → ℝ) :
    (∫ t, Grid.column D M F c w t * chance (n+1) D t * radius D t ∂simplex n 1) ≤
      (B*(2*(D:ℝ)^2)) * (reciprocal w * Grid.sq F w) := by
  by_cases hz : 0 ∈ w
  · simp [Grid.sq,Grid.column,fd_null w F hz]
  obtain ⟨u,rfl⟩ := Grid.lower hz
  obtain ⟨hl,hg⟩ := Grid.mem.mp hw
  rw [higher_len] at hl
  rw [higher_sum] at hg
  have hi : STest (n+1) (mon u) := by rw [← hl];exact mon_test _
  have hj : STest (n+1) (mon (higher u)) := by rw [← hl,← higher_len u];exact mon_test _
  have hr := continuous_STest (rad_cont hD) (n+1)
  have he : ((higher u).prod:ℝ)*(∫ t, (mon (higher u) t * probe M t * c t) *
        chance (n+1) D t * radius D t ∂simplex n 1) ≤
      ∫ t, mon u t * radius D t * chance (n+1) D t * c t ∂simplex n 1 := by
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
    (radial_compare hc hp hm hD hl hg hB)
  simp only [Grid.column,mul_assoc ((D.factorial:ℝ)*(fd (higher u) F)^2),integral_const_mul]
  rw [Grid.sq,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (higher_prod _)]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hh
    (sq_nonneg (fd (higher u) F))).trans_eq ?_)
  · ring
  · ring

#print axioms column_bound

end EHReflect.Resolution.Radius
