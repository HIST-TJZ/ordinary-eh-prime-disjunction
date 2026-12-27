import EHReflect.OccupiedSum
import EHReflect.OccupiedMon

/-! The probability of covering all coordinates supplies the missing positive exponents. -/
noncomputable section
namespace EHReflect.Resolution.Occupied
open Finset Moments Grid Geo Limit Filter Set MeasureTheory

variable {u w : Word} {D n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem chance_compare (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hu : u.length = n+1) (hg : grade u = D) (hB : 0 ≤ B) :
    (∫ t, mon u t * chance (n+1) D t * c t ∂simplex n 1) ≤
      B*(∫ t, mon u t ∂simplex n 1) := by
  have hm₀ : STest (n+1) (mon u) := by rw [← hu];exact mon_test _
  have he (w : Word) (hw : w ∈ full (n+1) D) :
      STest (n+1) (fun t => mon u t * basis D w t) := by
    have h : STest (n+1) (mon w) := by rw [← (full_mem.mp hw).1];exact mon_test _
    exact hm₀.mul ((STest.const _ _).mul h)
  have h₁ : (∫ t, mon u t * chance (n+1) D t ∂simplex n 1) ≤
      (∫ t, mon u t ∂simplex n 1) := by
    apply integral_mono_ae ((hm₀.mul (chance_test _ _)).integrable le_rfl) (hm₀.integrable le_rfl)
    filter_upwards [simplex_ae n 1,simplex_box n (s:=1) le_rfl] with t ht hb
    exact mul_le_of_le_one_right (mon_bounds u hb.2).1 (chance_le hb.2 ht.2.2 ht.1 _)
  apply le_trans _ (mul_le_mul_of_nonneg_left h₁ hB)
  simp only [chance,mul_sum,sum_mul]
  rw [integral_finset_sum _ (fun w hw => ((he w hw).mul (hc _)).integrable le_rfl),
    integral_finset_sum _ (fun w hw => (he w hw).integrable le_rfl),mul_sum]
  apply sum_le_sum
  intro w hw
  obtain ⟨hl,hs,hp⟩ := full_mem.mp hw
  have hz := product_compare hm hu hg hl hs hp
  have hh : ∀ t, mon u t * basis D w t = (D.factorial:ℝ)*(mon u t * mon w t) := by
    intro t
    rw [basis,mul_left_comm]
  simp_rw [hh,mul_assoc (D.factorial:ℝ),integral_const_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

theorem occupied_cost (hc : AllTests c) (hp : Almost (fun t => 0 ≤ c t))
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hw : w ∈ counts (n+1) D) (hD : 0 < D) (hB : 0 ≤ B) (M : ℕ) (F : ℕ → ℝ) :
    (∫ t, Grid.column D M F c w t * chance (n+1) D t ∂simplex n 1) ≤ B*(D * Grid.sq F w) := by
  by_cases hz : 0 ∈ w
  · simp [Grid.sq,Grid.column,fd_null w F hz]
  obtain ⟨u,rfl⟩ := Grid.lower hz
  obtain ⟨hl,hg⟩ := Grid.mem.mp hw
  rw [higher_len] at hl
  rw [higher_sum] at hg
  have hi : STest (n+1) (mon u) := by rw [← hl];exact mon_test _
  have hj : STest (n+1) (mon (higher u)) := by rw [← hl,← higher_len u];exact mon_test _
  have he : ((higher u).prod:ℝ)*(∫ t, (mon (higher u) t * probe M t * c t) *
        chance (n+1) D t ∂simplex n 1) ≤ B*(∫ t, mon u t ∂simplex n 1) := by
    refine le_trans ?_ (chance_compare hc hm hl hg hB)
    rw [← integral_const_mul]
    apply integral_mono_ae
      (((((hj.mul (continuous_STest (probeCont M) _)).mul (hc _)).mul (chance_test _ _)).integrable
        le_rfl).const_mul _)
      (((hi.mul (chance_test _ _)).mul (hc _)).integrable le_rfl)
    filter_upwards [simplex_box n (s:=1) le_rfl,hp n] with t ht ht'
    have ho := mul_le_mul_of_nonneg_right (Grid.lowered M _ ht.2 (ht.1.trans hl.symm)) ht'
    exact (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_right ho (chance_nn ht.2 (n+1) D)).trans_eq (by ring))
  simp only [Grid.column,mul_assoc ((D.factorial:ℝ)*(fd (higher u) F)^2),integral_const_mul]
  rw [Grid.sq,← mul_div_assoc,← mul_div_assoc,le_div_iff₀ (higher_prod _)]
  refine le_trans (le_of_eq ?_)
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg D.factorial))
      (sq_nonneg (fd (higher u) F))).trans_eq ?_)
  · ring
  · rw [mul_left_comm (D.factorial:ℝ),mono_norm hl hg hD]
    ring

#print axioms chance_compare
#print axioms occupied_cost

end EHReflect.Resolution.Occupied
