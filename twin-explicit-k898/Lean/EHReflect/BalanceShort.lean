import EHReflect.BalanceSum

/-! Short boundary control and the recursion for the remaining interval. -/
noncomputable section
namespace EHReflect.Moments.Balanced
open MeasureTheory Filter Set Topology

variable {n : ℕ} {b s C d D : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem short (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hs : s ≤ 4*d) (hw : Rise w) :
    |testIntegral f s z d w| ≤ d * (8*cost n C D d) := by
  have hcost := nonneg n hC hD (hb.trans_le hbd)
  have hd := hb.trans_le hbd
  rcases le_total s d with h₀|h₀
  · rw [test_zero h.base.pos.le h₀,abs_zero]; positivity
  have hi (p : ℝ) := skew_integrable (h.base.all hf) (edge_scale p hw h.base.pos).meas (A:=1)
    (fun x _ => (edge_scale p hw h.base.pos).abs x)
  have he (p : ℝ) := skew h hf ht hD hd h₀ (edge_scale p hw h.base.pos) hn
  rw [test_scale,abs_mul,abs_of_pos h.base.pos]
  simp only [window,sub_mul]
  rw [intervalIntegral.integral_sub (hi d) (hi (2*d))]
  have hu := (abs_sub _ _).trans (add_le_add (he d) (he (2*d)))
  refine (mul_le_mul hs hu (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem tail (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hs : 4*d ≤ s) (hw : Rise w) :
    (∫ u in s-2*d..s, |childIntegral f s z d w u|) ≤ d*(d*(8*cost n C D d)) := by
  have hd := hb.trans_le hbd
  have hi := h.base.child_int hf hd.le hw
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
      |childIntegral f s z d w u| ≤ d*(8*cost n C D d) := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    have he := ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo h₁ h₃) h.child
    filter_upwards [he,ae_restrict_mem measurableSet_Ioo] with u hu hm
    exact short hu hf ht hb hbd hC hD hn (by linarith [hm.1]) hw
  refine (integral_comparison_ae h₂ hi₁ (intervalIntegral.intervalIntegrable_const _) he₂).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem recursive (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hD : 0 ≤ D) (hn : 0 < n)
    (hs : 4*d ≤ s) (hw : Rise w) :
    (s-2*d)*|testIntegral f s z d w| ≤ d*(d*(8*cost n C D d)) +
      (d*(10*C))*√b*√(s-2*d) +
      ∫ u in (0:ℝ)..s-2*d, |childIntegral f s z d (lifted s d w) u| := by
  have hd := hb.trans_le hbd
  have hs' : 2*d < s := by linarith
  have hw' := lifted_rise hs' hw
  have hi := h.base.child_int hf hd.le hw'
  have h₁ : 0 ≤ s-2*d := by linarith
  have h₂ : s-2*d ≤ s := by linarith
  have hi₁ := restrict_start hi le_rfl h₁ h₂
  have hi₂ := restrict_start hi h₁ h₂ le_rfl
  have he := h.base.comparison hf ht hb hbd hC hs hw
  have h₃ := tail h hf ht hb hbd hC hD hn hs hw'
  have h₄ := intervalIntegral.abs_integral_le_integral_abs (μ:=volume)
    (f:=childIntegral f s z d (lifted s d w)) h.base.pos.le
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂] at h₄
  rw [abs_sub_comm] at he
  have H (X Y : ℝ) : |X| ≤ |X-Y| + |Y| := by simpa using abs_add_le (X-Y) Y
  have H' := H ((s-2*d)*testIntegral f s z d w)
    (∫ u in (0:ℝ)..s, childIntegral f s z d (lifted s d w) u)
  rw [abs_mul,abs_of_nonneg h₁] at H'
  linarith only [H',he,h₃,h₄]


#print axioms short
#print axioms tail
#print axioms recursive
end EHReflect.Moments.Balanced
