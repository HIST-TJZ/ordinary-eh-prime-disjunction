import EHReflect.SliceMask224
import Mathlib.Data.Complex.ExponentialBounds

noncomputable section
namespace EHReflect.Resolution.Thin57
open Finset Short

theorem log_factor_lower {u e : ℝ} (hu : 0≤u) (he : 0≤e) (he' : e<1) (hle : u≤e) :
    -u/(1-e)≤Real.log (1-u) := by
  have hpos : 0<1-u := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hh
  have h : -u/(1-u)≤Real.log (1-u) := by
    have heq : (1-u)⁻¹-1=u/(1-u) := by field_simp [hpos.ne'] <;> ring
    rw [heq] at hh
    simpa [neg_div] using neg_le_neg hh
  exact (by
    have hh := div_le_div_of_nonneg_left hu (show 0<1-e by linarith) (show 1-e≤1-u by linarith)
    simpa [neg_div] using neg_le_neg hh : -u/(1-e)≤-u/(1-u)).trans h

theorem product_lower {P : Finset ℕ} {u : ℕ→ℝ} {e M : ℝ}
    (he : 0≤e) (he' : e<1) (hu : ∀ p∈P,0≤u p ∧ u p≤e)
    (hm : (∑ p∈P,u p)≤M) :
    Real.exp (-M/(1-e))≤∏ p∈P,(1-u p) := by
  have hp (p) (hp : p∈P) : 0<1-u p := by linarith only [he', (hu p hp).2]
  have hprod : 0<∏ p∈P,(1-u p) := prod_pos hp
  apply (Real.le_log_iff_exp_le hprod).mp
  rw [Real.log_prod _ _ (fun p hp' => (hp p hp').ne')]
  calc
    -M/(1-e) ≤ -(∑ p∈P,u p)/(1-e) := by
      exact div_le_div_of_nonneg_right (neg_le_neg hm) (by linarith)
    _ = ∑ p∈P,-u p/(1-e) := by rw [← sum_div,← sum_neg_distrib]
    _ ≤ _ := sum_le_sum fun p hp' => log_factor_lower (hu p hp').1 he he' (hu p hp').2

theorem keep_band_lower {P : Finset ℕ}
    (hP : ∀ p∈P,(1000:ℝ)≤p)
    (hm : (∑ p∈P,1/(p:ℝ))≤72/100) :
    12/25≤Thin.keep P := by
  have hp := product_lower (u:=fun p=>1/(p:ℝ)) (e:=1/1000) (M:=72/100)
    (by norm_num) (by norm_num)
    (fun p hp=>⟨by positivity,one_div_le_one_div_of_le (by norm_num) (hP p hp)⟩) hm
  have hsmall : Real.exp (73/100)≤25/12 := by
    have h := Real.exp_bound' (x:=73/100) (n:=8) (by norm_num) (by norm_num) (by norm_num)
    exact h.trans (by norm_num [Finset.sum_range_succ,Nat.factorial])
  have hle : -(73/100:ℝ)≤-(72/100)/(1-1/1000) := by norm_num
  have h := (Real.exp_le_exp.mpr hle).trans hp
  rw [Real.exp_neg] at h
  exact (by
    rw [← one_div,le_div_iff₀ (Real.exp_pos _)]
    linarith only [mul_le_mul_of_nonneg_left hsmall (show 0≤(12/25:ℝ) by norm_num)] : (12/25:ℝ)≤(Real.exp (73/100))⁻¹).trans h

theorem random_euler_lower {P : Finset ℕ} (hP : ∀ p∈P,(1000:ℝ)≤p)
    (hm : (∑ p∈P,1/(p:ℝ))≤549/10) :
    4/11≤∏ p∈P,(1-heat/(p:ℝ)) := by
  have H : (∑ p∈P,heat/(p:ℝ))≤heat*(549/10) := by
    simp_rw [div_eq_mul_inv,← mul_sum]
    exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hm) heat_pos.le
  have hp := product_lower (u:=fun p=>heat/(p:ℝ)) (e:=1/57000) (M:=heat*(549/10))
    (by norm_num) (by norm_num) (fun p hp=>⟨by have := heat_pos; positivity,by
      unfold heat
      apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : 0<(1000:ℝ)) (hP p hp))).mpr
      linarith only [hP p hp]⟩) H
  have hle : -(1:ℝ)≤-(heat*(549/10))/(1-1/57000) := by norm_num [heat]
  have h := (Real.exp_le_exp.mpr hle).trans hp
  rw [Real.exp_neg] at h
  apply le_trans _ h
  rw [← one_div,le_div_iff₀ (Real.exp_pos _)]
  linarith only [Real.exp_one_lt_d9]

#print axioms keep_band_lower
#print axioms random_euler_lower
end EHReflect.Resolution.Thin57
