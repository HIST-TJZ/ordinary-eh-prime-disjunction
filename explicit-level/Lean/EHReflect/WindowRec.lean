import EHReflect.WindowSwap

/-! Split off the short tail before applying the Volterra comparison. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

variable {n : ℕ} {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem restrict_start {g : ℝ → ℝ} {p q : ℝ} (hi : IntervalIntegrable g volume 0 s)
    (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q ≤ s) : IntervalIntegrable g volume p q :=
  hi.mono_set (by
    rw [uIcc_of_le hpq,uIcc_of_le (hp.trans (hpq.trans hq))]
    exact Icc_subset_Icc hp hq)

theorem Strong.child_int (h : Strong f b C s z) (hf : AllTests f)
    (hd : 0 ≤ d) (hw : Rise w) :
    IntervalIntegrable (fun u => |childIntegral f s z d w u|) volume 0 s :=
  int_abs (child_swap hf h.box h.pos.le h.le hd hw).2.1

theorem Strong.short_tail (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hs : 4*d ≤ s) (hw : Rise w) :
    (∫ u in s-2*d..s, |childIntegral f s z d w u|) ≤ d*(d*(8*shortCost n a b C d)) := by
  have hd := hb.trans_le hbd
  have hi := h.child_int hf hd.le hw
  have h₁ : 0 ≤ s-2*d := by linarith
  have h₂ : s-2*d ≤ s-d := by linarith
  have h₃ : s-d ≤ s := by linarith
  have hi₁ := restrict_start hi h₁ h₂ h₃
  have hi₂ := restrict_start hi (h₁.trans h₂) h₃ le_rfl
  have he₁ : (∫ u in s-d..s, |childIntegral f s z d w u|) = 0 := by
    rw [intervalIntegral.integral_of_le h₃]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [childIntegral,test_zero (sub_nonneg.mpr hu.2) (by linarith [hu.1]),abs_zero]
    rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,he₁,add_zero]
  have he₂ : ∀ᵐ u ∂volume.restrict (Ioc (s-2*d) (s-d)),
      |childIntegral f s z d w u| ≤ d*(8*shortCost n a b C d) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h₁ h₃) h.child
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with u hu hm
    exact hu.short hf ht hb hbd hC ha hn (by linarith [hm.1]) hw
  refine (integral_comparison_ae h₂ hi₁ (intervalIntegral.intervalIntegrable_const _) he₂).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem Strong.recursive_bound (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hs : 4*d ≤ s) (hw : Rise w) :
    (s-2*d)*|testIntegral f s z d w| ≤ d*(d*(8*shortCost n a b C d)) +
      (d*(10*C))*√b*√(s-2*d) +
      ∫ u in (0:ℝ)..s-2*d, |childIntegral f s z d (lifted s d w) u| := by
  have hd := hb.trans_le hbd
  have hs' : 2*d < s := by linarith
  have hw' := lifted_rise hs' hw
  have hi := h.child_int hf hd.le hw'
  have h₁ : 0 ≤ s-2*d := by linarith
  have h₂ : s-2*d ≤ s := by linarith
  have hi₁ := restrict_start hi le_rfl h₁ h₂
  have hi₂ := restrict_start hi h₁ h₂ le_rfl
  have he := h.comparison hf ht hb hbd hC hs hw
  have h₃ := h.short_tail hf ht hb hbd hC ha hn hs hw'
  have h₄ := intervalIntegral.abs_integral_le_integral_abs (μ:=volume)
    (f:=childIntegral f s z d (lifted s d w)) h.pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂] at h₄
  rw [abs_sub_comm] at he
  have H (X Y : ℝ) : |X| ≤ |X-Y| + |Y| := by simpa using abs_add_le (X-Y) Y
  have H' := H ((s-2*d)*testIntegral f s z d w)
    (∫ u in (0:ℝ)..s, childIntegral f s z d (lifted s d w) u)
  rw [abs_mul,abs_of_nonneg h₁] at H'
  linarith only [H',he,h₃,h₄]

#print axioms Strong.recursive_bound
end EHReflect.Moments
