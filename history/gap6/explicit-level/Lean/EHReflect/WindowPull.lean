import EHReflect.Window

/-! Splitting the larger of two complementary coordinates. -/
noncomputable section
namespace EHReflect.Moments
open MeasureTheory Set Filter

def descended (f : Parts → ℝ) (s : ℝ) (z : Parts) (x : ℝ) :=
  ∫ u in (0:ℝ)..s-x, skew f (s-u) (u::z) x

variable {a b s C d : ℝ} {w : ℝ → ℝ} {f : Parts → ℝ} {z : Parts}

theorem skew_child (hf : AllTests f) (ht : TailSym f) (hz : inBox z) (hs : s ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) s) :
    descended f s z x - (s-x)*skew f s z x =
    side f (x::(s-x)::z) - error f ((s-x)::x::z) := by
  have hy : s-x ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr hx.2,(sub_le_self _ hx.1).trans hs⟩
  have hx' : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans hs⟩
  have h₁ := (hf.cons hx').slice_test hy hz
  have h₂ := hf.slice_test hy (hz.cons hx')
  have he : descended f s z x =
      ∫ u in (0:ℝ)..s-x, f (x::u::(s-x-u)::z)-f (u::(s-x-u)::x::z) := by
    have hu := intervalIntegral.integral_comp_sub_left (a:=0) (b:=s-x)
      (fun u => skew f (s-u) (u::z) x) (s-x)
    rw [sub_self,sub_zero] at hu
    rw [descended,← hu]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [skew,show s-(s-x-u)-x=u by ring]
    exact congrArg (f (x::u::(s-x-u)::z) - ·)
      (ht u (x::(s-x-u)::z) ((s-x-u)::x::z) (List.Perm.swap _ _ _))
  rw [he,intervalIntegral.integral_sub h₁ h₂,skew,side_eq,error_eq]
  ring

theorem root_gain {y : ℝ} (hb : 0 < b) (hy : b ≤ y) (hC : 0 ≤ C)
    (h₁ : y ≤ 2*a) :
    4*(C*y)*√(b/y)+C*b ≤ 10*C*√b*√a := by
  have hp := hb.trans_le hy
  have ha : 0 < a := by linarith
  have he : y*√(b/y) = √b*√y := by
    rw [Real.sqrt_div hb.le,← mul_div_assoc,div_eq_iff (Real.sqrt_pos.mpr hp).ne',mul_assoc,
      Real.mul_self_sqrt hp.le,mul_comm]
  have h₂ : √y ≤ 2*√a := by
    nlinarith [Real.sq_sqrt hp.le,Real.sq_sqrt ha.le,Real.sqrt_pos.mpr ha]
  have h₃ : b ≤ √b*√y := by
    rw [← Real.sqrt_mul hb.le]
    exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (Real.sqrt_pos.mpr hb).le
  have h₅ := mul_le_mul_of_nonneg_left (show 4*(y*√(b/y))+b ≤ 10*√b*√a by
    rw [he]; linarith only [h₃,h₄]) hC
  linarith only [h₅]

theorem Strong.skew_pull (h : Strong f b C s z) (hf : AllTests f) (ht : TailSym f)
    (hb : 0 < b) (hbd : b ≤ d) (hC : 0 ≤ C) (hs : 4*d ≤ s) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 s), x ∈ Ioc d (2*d) →
    |descended f s z x - (s-x)*skew f s z x| ≤ 10*C*√b*√(s-2*d) := by
  have hh := simplex_pair_ae h.le (ae_bring (le_refl 1) h.pos.le h.le (h.head 1))
  have ho := simplex_pair_ae h.le (h.other 0)
  filter_upwards [hh,ho,ae_restrict_mem measurableSet_Ioo] with x hx hy hm ha
  have he : |error f ((s-x)::x::z)| ≤ C*b := hx
  have he' : |side f (x::(s-x)::z)| ≤ 4*(C*(s-x))*√(b/(s-x)) := hy
  rw [skew_child hf ht h.box h.le (Ioo_subset_Icc_self hm)]
  exact (abs_sub _ _).trans ((add_le_add he' he).trans
    (root_gain hb (by linarith [ha.2]) hC (by linarith [hm.1])))

def lifted (s d : ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  (s-2*d)/(s-min x (2*d)) * w x

theorem lifted_rise (hs : 2*d < s) (hw : Rise w) : Rise (lifted s d w) := by
  apply Rise.mul _ hw
  have h₀ (x : ℝ) : 0 < s-min x (2*d) := sub_pos.mpr (lt_of_le_of_lt (min_le_right _ _) hs)
  refine ⟨?_,fun x => div_nonneg (sub_pos.mpr hs).le (h₀ x).le,?_⟩
  · intro x y hxy
    exact div_le_div_of_nonneg_left (sub_pos.mpr hs).le (h₀ _)
      (sub_le_sub_left (min_le_min_right _ hxy) _)
  · intro x
    exact (div_le_one (h₀ x)).mpr (sub_le_sub_left (min_le_right _ _) _)

theorem lifted_exact (hd : 0 ≤ d) (hs : 2*d < s) (w : ℝ → ℝ) (x : ℝ) :
    window d (lifted s d w) x * (s-x) = (s-2*d)*window d w x := by
  by_cases h : x ∈ Ioc d (2*d)
  · have hx : 0 < s-x := sub_pos.mpr (h.2.trans_lt hs)
    rw [window_mem h,window_mem h,lifted,min_eq_left h.2]
    field_simp
  rw [window_out hd h,window_out hd h,zero_mul,mul_zero]

#print axioms Strong.skew_pull
end EHReflect.Moments
