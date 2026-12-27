import EHReflect.Window
import EHReflect.BernSkew

/-! Uniform small-total discrepancy, with explicit polynomial degree and transition radius. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter

def shortCost (n : ℕ) (a b C d : ℝ) :=
  16*((n:ℝ)+2)^2*C*√(b/d) + 2*C*bernCost a n

variable {n : ℕ} {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem short_nn (n : ℕ) (ha : 0 < a) (hC : 0 ≤ C) (b d : ℝ) :
    0 ≤ shortCost n a b C d := by unfold shortCost bernCost; positivity

theorem Strong.mono_skew (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hs : d ≤ s) (hC : 0 ≤ C)
    (ha : 0 < a) (hn : 0 < (n:ℝ)) (hw : Rise w) :
    |∫ x in (0:ℝ)..1, w x * pairSkew (scaled f s z) x| ≤ shortCost n a b C d := by
  refine weighted_skew (h.all hf) hw ha hn hC h.scale_bound ?_
  intro k hk
  have h₁ := h.scaled_moment hf ht hb (hbd.trans hs) hC
    (w:=[k,n-k]) (by simp)
  have h₂ := h.scaled_moment hf ht hb (hbd.trans hs) hC
    (w:=[n-k,k]) (by simp)
  rw [(two_grade hk).1,Nat.cast_add,Nat.cast_ofNat] at h₁
  rw [(two_grade hk).2,Nat.cast_add,Nat.cast_ofNat,abs_sub_comm] at h₂
  apply (abs_sub_le _ (scaled f s z [1]) _).trans
  have h₃ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hb.le (hb.trans_le hbd) hs)
  have h₄ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 16*((n:ℝ)+2)^2*C by positivity)
  linarith only [h₁,h₂,h₄]

theorem edge_scale (p : ℝ) (hw : Rise w) (hs : 0 < s) :
    Rise (fun x => edge p w (s*x)) := by
  have hh := edge_rise p hw
  exact ⟨fun _ _ h => hh.mono (mul_le_mul_of_nonneg_left h hs.le),fun _ => hh.nn _,fun _ => hh.le _⟩

theorem skew_scale (f : Parts → ℝ) (s : ℝ) (z : Parts) (x : ℝ) :
    skew f s z (s*x) = pairSkew (scaled f s z) x := by
  simp [skew,pairSkew,scaled,dilate,mul_sub]

theorem test_scale (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ) (w : ℝ → ℝ) :
    testIntegral f s z d w =
      s * ∫ x in (0:ℝ)..1, window d w (s*x) * pairSkew (scaled f s z) x := by
  have he := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1)
    (fun x => window d w x * skew f s z x) s
  rw [smul_eq_mul,mul_zero,mul_one] at he
  simp only [skew_scale] at he
  exact he.symm

theorem test_zero (hs : 0 ≤ s) (hs' : s ≤ d) (f : Parts → ℝ) (z : Parts) (w : ℝ → ℝ) :
    testIntegral f s z d w = 0 := by
  rw [testIntegral,intervalIntegral.integral_of_le hs]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hn : x ∉ Ioc d (2*d) := fun ht => (not_le.mpr ht.1) (hx.2.trans hs')
  rw [window_out (hs.trans hs') hn,zero_mul]
  rfl

theorem Strong.short (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (ha : 0 < a) (hn : 0 < (n:ℝ))
    (hs : s ≤ 4*d) (hw : Rise w) :
    |testIntegral f s z d w| ≤ d * (8*shortCost n a b C d) := by
  have hD := short_nn n ha hC b d
  have hd := hb.trans_le hbd
  rcases le_total s d with h₀|h₀
  · rw [test_zero h.pos.le h₀,abs_zero]; positivity
  have hi (p : ℝ) := skew_integrable (h.all hf) (edge_scale p hw h.pos).meas (A:=1)
    (fun x _ => (edge_scale p hw h.pos).abs x)
  have he (p : ℝ) := h.mono_skew hf ht hb hbd h₀ hC ha hn (edge_scale p hw h.pos)
  rw [test_scale,abs_mul,abs_of_pos h.pos]
  simp only [window,sub_mul]
  rw [intervalIntegral.integral_sub (hi d) (hi (2*d))]
  have hu := (abs_sub _ _).trans (add_le_add (he d) (he (2*d)))
  refine (mul_le_mul hs hu (abs_nonneg _) (by positivity)).trans_eq ?_
  ring

#print axioms Strong.short
end EHReflect.Moments
