import EHReflect.RadiusMark

/-! A fully occupied second draw allows the first degree to drop by one. -/
noncomputable section
namespace EHReflect.Resolution.Radius
open Finset Filter Set MeasureTheory
open scoped ContDiff

open Moments Grid Geo Limit Occupied

variable {u w : Word} {D n : ℕ} {c : Parts → ℝ} {B : ℝ}

theorem lower_product {c : Parts → ℝ} {B : ℝ}
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hu : u.length = n+1) (hg : grade u ≤ D) (hw : w.length = n+1)
    (hs : w.sum = D) (hp : 0 ∉ w) :
    (∫ t, mon u t * mon w t * c t ∂simplex n 1) ≤
      B*(∫ t, mon u t * mon w t ∂simplex n 1) := by
  obtain ⟨z,hz,hn,hv,a,ha,he⟩ := product (hu.trans hw.symm) hp
  have hd : grade z ≤ 2*D := by unfold grade at hg ⊢; omega
  have ht := (oneDom hm).bound z (hz.trans hu) hn hd
  simp only [mul_one] at ht
  simp_rw [he,mul_assoc a,integral_const_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left ht ha

theorem lower_chance (hc : AllTests c)
    (hm : ∀ w : Word, w.length = n+1 → 0 ∉ w → grade w ≤ 2*D → integralMom c w ≤ B)
    (hu : u.length = n+1) (hg : grade u ≤ D) (hB : 0 ≤ B) :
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
  have hz := lower_product hm hu hg hl hs hp
  have hh : ∀ t, mon u t * basis D w t = (D.factorial:ℝ)*(mon u t * mon w t) := by
    intro t
    rw [basis,mul_left_comm]
  simp_rw [hh,mul_assoc (D.factorial:ℝ),integral_const_mul]
  rw [mul_left_comm B]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

#print axioms lower_product
#print axioms lower_chance

end EHReflect.Resolution.Radius
