import EHReflect.SupportBand
import Mathlib.Analysis.SpecialFunctions.Integrals
noncomputable section
namespace EHReflect
open MeasureTheory Finset Set
variable {u v s : ℝ} {f : Parts → ℝ} {w : ℕ → ℝ}
theorem band_bound_cube (hu : 0 < u) (huv : u ≤ v) (hvs : v < s) (hs' : s ≤ 1)
    (hf : ∀ k, STest k f) (hf0 : ∀ l, 0 ≤ f l) (hy : SymmetricTest f)
    (hw : ∀ i, 0 ≤ w i) (m : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hnext : ∀ x ∈ Ioc u v, rankTotal m u (s-x) (fun i => w (i+1)) (fun l => f (x::l))
      ≤ x^4 * B) :
    bandTotal (m+1) u v s w f ≤ (v^4-u^4)*B/4 := by
  have hv := hu.trans_le huv
  have hs := hv.trans hvs
  refine (bandRows_bound hu huv hvs hs' hf hf0 hy hw m).trans ?_
  have hi := bandRows_integrable hu hs.le hs' hf m v w
  have h₁ : IntervalIntegrable (bandRows m u v s w f) volume 0 v :=
    hi.mono_set (by rw [uIcc_of_le hv.le,uIcc_of_le hs.le]; exact Icc_subset_Icc le_rfl hvs.le)
  have h₂ : IntervalIntegrable (bandRows m u v s w f) volume v s :=
    hi.mono_set (by rw [uIcc_of_le hvs.le,uIcc_of_le hs.le]; exact Icc_subset_Icc hv.le le_rfl)
  have h₃ : (∫ x in v..s, bandRows m u v s w f x) = 0 := by
    rw [intervalIntegral.integral_of_le hvs.le]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [bandRows_eq,below,if_neg (not_le.mpr hx.1),mul_zero,zero_mul]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,h₃,add_zero]
  have h₄ := h₁.mono_set (by rw [uIcc_of_le hu.le,uIcc_of_le hv.le]; exact Icc_subset_Icc le_rfl huv)
  have h₅ := h₁.mono_set (by rw [uIcc_of_le huv,uIcc_of_le hv.le]; exact Icc_subset_Icc hu.le le_rfl)
  have h₆ : (∫ x in (0:ℝ)..u, bandRows m u v s w f x) = 0 := by
    rw [intervalIntegral.integral_of_le hu.le]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [bandRows_eq,densityAtom,sieveGate,if_neg (not_lt.mpr hx.2),zero_mul,zero_mul]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals h₄ h₅,h₆,zero_add]
  rw [show (v^4-u^4)*B/4 = ∫ x in u..v, B*x^3 by
    rw [intervalIntegral.integral_const_mul,integral_pow]
    norm_num
    ring]
  apply intervalIntegral.integral_mono_on huv h₅
    ((continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _)
  intro x hx
  rw [bandRows_eq,below,if_pos hx.2,mul_one,densityAtom,sieveGate]
  split
  · next h =>
      have hx' := hu.trans h
      exact (mul_le_mul_of_nonneg_left (hnext x ⟨h,hx.2⟩) (by positivity : 0 ≤ 1/x)).trans_eq
        (by field_simp; ring)
  · rw [zero_mul]; exact mul_nonneg hB (pow_nonneg (hu.le.trans hx.1) _)
#print axioms band_bound_cube
end EHReflect
