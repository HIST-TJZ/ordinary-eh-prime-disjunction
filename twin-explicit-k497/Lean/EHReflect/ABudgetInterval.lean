import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Sound real interval arithmetic with explicit endpoint inequalities.
Generated certificates supply endpoints as rational numerals and discharge the
finite arithmetic via norm_num / kernel decide, without native_decide. -/
namespace EHReflect.Resolution.ABudget.Interval
def Holds (l u x : ℝ) : Prop := l ≤ x ∧ x ≤ u

theorem add {l u l' u' a b x y : ℝ} (hx : Holds l u x) (hy : Holds l' u' y)
    (hl : a ≤ l+l') (hu : u+u' ≤ b) : Holds a b (x+y) :=
  ⟨hl.trans (add_le_add hx.1 hy.1),(add_le_add hx.2 hy.2).trans hu⟩

theorem neg {l u a b x : ℝ} (hx : Holds l u x)
    (hl : a ≤ -u) (hu : -l ≤ b) : Holds a b (-x) :=
  ⟨hl.trans (neg_le_neg hx.2),(neg_le_neg hx.1).trans hu⟩

theorem mul {l u l' u' a b x y : ℝ} (hx : Holds l u x) (hy : Holds l' u' y)
    (hla : a ≤ l*l') (hlb : a ≤ l*u') (hlc : a ≤ u*l') (hld : a ≤ u*u')
    (hua : l*l' ≤ b) (hub : l*u' ≤ b) (huc : u*l' ≤ b) (hud : u*u' ≤ b) :
    Holds a b (x*y) := by
  constructor
  · by_cases hp : 0 ≤ y
    · apply le_trans _ (mul_le_mul_of_nonneg_right hx.1 hp)
      by_cases hl : 0 ≤ l
      · exact hla.trans (mul_le_mul_of_nonneg_left hy.1 hl)
      · exact hlb.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hl))
    · apply le_trans _ (mul_le_mul_of_nonpos_right hx.2 (le_of_not_ge hp))
      by_cases hu : 0 ≤ u
      · exact hlc.trans (mul_le_mul_of_nonneg_left hy.1 hu)
      · exact hld.trans (mul_le_mul_of_nonpos_left hy.2 (le_of_not_ge hu))
  · by_cases hp : 0 ≤ y
    · apply le_trans (mul_le_mul_of_nonneg_right hx.2 hp)
      by_cases hu : 0 ≤ u
      · exact (mul_le_mul_of_nonneg_left hy.2 hu).trans hud
      · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hu)).trans huc
    · apply le_trans (mul_le_mul_of_nonpos_right hx.1 (le_of_not_ge hp))
      by_cases hl : 0 ≤ l
      · exact (mul_le_mul_of_nonneg_left hy.2 hl).trans hub
      · exact (mul_le_mul_of_nonpos_left hy.1 (le_of_not_ge hl)).trans hua

theorem inv {l u a b x : ℝ} (hx : Holds l u x) (hp : 0 < l)
    (hl : a*u ≤ 1) (hu : 1 ≤ b*l) : Holds a b x⁻¹ := by
  have hxp := hp.trans_le hx.1
  have hup := hxp.trans_le hx.2
  constructor
  · have h1 : a ≤ 1/u := (le_div_iff₀ hup).mpr hl
    rw [one_div] at h1
    exact h1.trans (inv_anti₀ hxp hx.2)
  · have h1 : 1/l ≤ b := (div_le_iff₀ hp).mpr hu
    rw [one_div] at h1
    exact (inv_anti₀ hp hx.1).trans h1

theorem expTaylor13 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    |Real.exp (-z) - ∑ m ∈ Finset.range 13, (-z)^m/m.factorial| ≤
      z^13*(14:ℝ)/((13:ℕ).factorial*13) := by
  have h : |-z| ≤ 1 := by simpa only [abs_neg,abs_of_nonneg hz0] using hz1
  have hh := Real.exp_bound (n:=13) h (by decide)
  simpa only [abs_neg,abs_of_nonneg hz0, Nat.reduceSucc, mul_div_assoc] using hh

theorem from_error {a b v e x : ℝ} (h : Holds a b v) (he : |x-v| ≤ e) :
    Holds (a-e) (b+e) x := by
  have h' := abs_le.mp he
  exact ⟨by linarith only [h.1,h'.1],by linarith only [h.2,h'.2]⟩

#print axioms mul
#print axioms inv
#print axioms expTaylor13
end EHReflect.Resolution.ABudget.Interval
