import EHReflect.CutsTelescope
import EHReflect.WindowEnd

/-! Feed the adjacent-cut inequality into the existing large-total recurrence.
The new small-total estimate is uniform in every frozen prefix. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Filter Set

def cutCost (n : ℕ) (b C d : ℝ) :=
  2*C/n + 40*C*√(b/d)*√(n:ℝ)

theorem cut_nn (n : ℕ) (hC : 0 ≤ C) (b d : ℝ) :
    0 ≤ cutCost n b C d := by unfold cutCost; positivity

variable {n : ℕ} {b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem Strong.cut_skew (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hs : d ≤ s) (hC : 0 ≤ C)
    (hn : 0 < n) (hw : Rise w) :
    |∫ x in (0:ℝ)..1, w x * pairSkew (scaled f s z) x| ≤ cutCost n b C d := by
  apply (Cuts.skew_bound h hf ht hb (hbd.trans hs) hC hw hn).trans
  have h₁ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hb.le (hb.trans_le hbd) hs)
  unfold cutCost
  gcongr

theorem Strong.cut_short (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hn : 0 < n)
    (hs : s ≤ 4*d) (hw : Rise w) :
    |testIntegral f s z d w| ≤ d * (8*cutCost n b C d) := by
  have hD := cut_nn n hC b d
  have hd := hb.trans_le hbd
  rcases le_total s d with h₀|h₀
  · rw [test_zero h.pos.le h₀,abs_zero]; positivity
  have hi (p : ℝ) := skew_integrable (h.all hf) (edge_scale p hw h.pos).meas (A:=1)
    (fun x _ => (edge_scale p hw h.pos).abs x)
  have he (p : ℝ) := h.cut_skew hf ht hb hbd h₀ hC hn (edge_scale p hw h.pos)
  rw [test_scale,abs_mul,abs_of_pos h.pos]
  simp only [window,sub_mul]
  rw [intervalIntegral.integral_sub (hi d) (hi (2*d))]
  have hu := (abs_sub _ _).trans (add_le_add (he d) (he (2*d)))
  refine (mul_le_mul hs hu (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem Strong.cut_tail (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hn : 0 < n)
    (hs : 4*d ≤ s) (hw : Rise w) :
    (∫ u in s-2*d..s, |childIntegral f s z d w u|) ≤ d*(d*(8*cutCost n b C d)) := by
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
      |childIntegral f s z d w u| ≤ d*(8*cutCost n b C d) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h₁ h₃) h.child
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with u hu hm
    exact hu.cut_short hf ht hb hbd hC hn (by linarith [hm.1]) hw
  refine (integral_comparison_ae h₂ hi₁ (intervalIntegral.intervalIntegrable_const _) he₂).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem Strong.cut_recursive (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hn : 0 < n)
    (hs : 4*d ≤ s) (hw : Rise w) :
    (s-2*d)*|testIntegral f s z d w| ≤ d*(d*(8*cutCost n b C d)) +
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
  have h₃ := h.cut_tail hf ht hb hbd hC hn hs hw'
  have h₄ := intervalIntegral.abs_integral_le_integral_abs (μ:=volume)
    (f:=childIntegral f s z d (lifted s d w)) h.pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂] at h₄
  rw [abs_sub_comm] at he
  have H (X Y : ℝ) : |X| ≤ |X-Y| + |Y| := by simpa using abs_add_le (X-Y) Y
  have H' := H ((s-2*d)*testIntegral f s z d w)
    (∫ u in (0:ℝ)..s, childIntegral f s z d (lifted s d w) u)
  rw [abs_mul,abs_of_nonneg h₁] at H'
  linarith only [H',he,h₃,h₄]

#print axioms Strong.cut_recursive
end EHReflect.Moments
