import EHReflect.TriInside
import EHReflect.WindowPull
import EHReflect.WindowSmall

/-! Fubini over all prefixes, including the dependent last component. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter

variable {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

def childIntegral (f : Parts → ℝ) (s : ℝ) (z : Parts) (d : ℝ) (w : ℝ → ℝ) (u : ℝ) :=
  testIntegral f (s-u) (u::z) d w

theorem child_swap (hf : AllTests f) (hz : inBox z) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hd : 0 ≤ d) (hw : Rise w) :
    IntervalIntegrable (fun x => window d w x * descended f s z x) volume 0 s ∧
    IntervalIntegrable (childIntegral f s z d w) volume 0 s ∧
    (∫ x in (0:ℝ)..s, window d w x * descended f s z x) =
      ∫ u in (0:ℝ)..s, childIntegral f s z d w u := by
  let g := fun x u => window d w x * skew f (s-u) (u::z) x
  have hm : Measurable (Function.uncurry g) := by
    have h₁ : Measurable (fun p : ℝ × ℝ => p.2::z) := mcons measurable_snd measurable_const
    have h₂ : Measurable (fun p : ℝ × ℝ => s-p.2-p.1) := (measurable_const.sub measurable_snd).sub measurable_fst
    exact ((window_meas d hw).comp measurable_fst).mul
      (((hf 0).meas.comp (mcons measurable_fst (mcons h₂ h₁))).sub
        ((hf 0).meas.comp (mcons h₂ (mcons measurable_fst h₁))))
  obtain ⟨B,_,hB⟩ := (hf (z.length+3)).bd
  have he := tri_inside (C:=B+B) hs hm (by
    intro x hx u hu
    have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hs'⟩
    have hu' : u ∈ Icc (0:ℝ) 1 := ⟨hu.1,by linarith [hu.2,hx.1]⟩
    have hy : s-u-x ∈ Icc (0:ℝ) 1 := ⟨by linarith [hu.2],by linarith [hu.1,hx.1]⟩
    unfold g
    rw [abs_mul,abs_of_nonneg (window_nn hd hw x)]
    refine (mul_le_of_le_one_left (abs_nonneg _) (window_le hd hw x)).trans ?_
    exact (abs_sub _ _).trans (add_le_add (hB _ rfl (((hz.cons hu').cons hy).cons hx'))
      (hB _ rfl (((hz.cons hu').cons hx').cons hy))))
  simp only [g,intervalIntegral.integral_const_mul] at he
  exact he

theorem Strong.trivial (h : Strong f b C s z) (hf : AllTests f) (hC : 0 ≤ C) (hd : 0 ≤ d)
    (hw : Rise w) : |testIntegral f s z d w| ≤ 2*C := by
  have hi := test_int hf h.box h.pos.le h.le hd hw
  apply (intervalIntegral.abs_integral_le_integral_abs h.pos.le).trans
  have he : (∫ _ in (0:ℝ)..s, 2*C) ≤ 2*C := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity) h.le
  apply le_trans _ he
  apply integral_comparison_ae h.pos.le (int_abs hi) (intervalIntegral.intervalIntegrable_const _)
  rw [← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [h.skew_bd] with x hx
  rw [abs_mul,abs_of_nonneg (window_nn hd hw x)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (window_le hd hw x)).trans hx

theorem Strong.comparison (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hs : 4*d ≤ s) (hw : Rise w) :
    |(∫ x in (0:ℝ)..s, childIntegral f s z d (lifted s d w) x) -
      (s-2*d)*testIntegral f s z d w| ≤ d*(10*C*√b*√(s-2*d)) := by
  have hd := hb.trans_le hbd
  have hs' : 2*d < s := by linarith
  have hw' := lifted_rise hs' hw
  have h₁ := test_int hf h.box h.pos.le h.le hd.le hw
  obtain ⟨h₂,_,he⟩ := child_swap hf h.box h.pos.le h.le hd.le hw'
  let B := 10*C*√b*√(s-2*d)
  have hB : 0 ≤ B := by unfold B; positivity
  have hu := (window_int d hw' 0 s).mul_const B
  rw [← he,testIntegral,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub h₂ (h₁.const_mul _)]
  apply (intervalIntegral.abs_integral_le_integral_abs h.pos.le).trans
  refine le_trans (b:=(∫ x in (0:ℝ)..s, window d (lifted s d w) x * B)) ?_ ?_
  · apply integral_comparison_ae h.pos.le (int_abs (h₂.sub (h₁.const_mul _))) hu
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [h.skew_pull hf ht hb hbd hC hs] with x hx
    rw [← mul_assoc (s-2*d),← lifted_exact hd.le hs' w x,mul_assoc,← mul_sub,abs_mul,
      abs_of_nonneg (window_nn hd.le hw' x)]
    by_cases hm : x ∈ Ioc d (2*d)
    · exact mul_le_mul_of_nonneg_left (hx hm) (window_nn hd.le hw' x)
    rw [window_out hd.le hm,zero_mul,zero_mul]
  · rw [intervalIntegral.integral_mul_const]
    exact mul_le_mul_of_nonneg_right (window_mass hd.le hs'.le hw') hB

#print axioms Strong.comparison
end EHReflect.Moments
