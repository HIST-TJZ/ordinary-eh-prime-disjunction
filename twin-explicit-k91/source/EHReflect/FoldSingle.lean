import EHReflect.FoldPull

/-! Use the uniform mixed estimate before and after reversal of the marked slots. -/
noncomputable section
namespace EHReflect.Moments.Fold
open MeasureTheory Set Filter Topology Balanced

variable {b s C D d : ℝ} {f : Parts → ℝ} {z : Parts}

def weighted (f : Parts → ℝ) (s : ℝ) (z : Parts) (x : ℝ) :=
  (s-x)*skew f s z x

theorem skewInt (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1) (hd : 0 ≤ d) (h : d ≤ s) :
    IntervalIntegrable (skew f s z) volume d s := by
  obtain ⟨B,_,hB⟩ := skew_box hf hz
  exact interval_bd (skew_meas hf _ _) (fun x hx => hB _ hs x ⟨hd.trans hx.1,hx.2⟩) h

theorem weightInt (hf : AllTests f) (hz : inBox z) (hs : s ≤ 1) (hd : 0 ≤ d) (h : d ≤ s) :
    IntervalIntegrable (weighted f s z) volume d s := by
  have ht : Continuous (fun x : ℝ => s-x) := continuous_const.sub continuous_id
  exact (skewInt hf hz hs hd h).continuousOn_mul ht.continuousOn

theorem near (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f) :
    ∀ᵐ x ∂volume.restrict (Ioo 0 s), |descended f s z x - weighted f s z x| ≤ 2*D := by
  have hh := simplex_pair_ae h.base.le
    (ae_bring (le_refl 1) h.base.pos.le h.base.le (h.base.head 1))
  have ho := simplex_pair_ae h.base.le (h.other 0)
  filter_upwards [hh,ho,ae_restrict_mem measurableSet_Ioo] with x hx hy hm
  have he : |error f ((s-x)::x::z)| ≤ C*b := hx
  have hu : |side f (x::(s-x)::z)| ≤ D := hy
  rw [weighted,skew_child hf ht h.base.box h.base.le (Ioo_subset_Icc_self hm)]
  exact (abs_sub _ _).trans (by linarith only [he,hu,h.large])

theorem replace (h : Flat f b C D s z) (hf : AllTests f) (ht : TailSym f)
    (hd : 0 ≤ d) (hs : d ≤ s) :
    |(∫ x in d..s, weighted f s z x) - (∫ x in d..s, descended f s z x)| ≤ 2*D*(s-d) := by
  have hi := (pull hf h.base.box h.base.le hd hs).1
  have hw := weightInt hf h.base.box h.base.le hd hs
  rw [abs_sub_comm,← intervalIntegral.integral_sub hi hw]
  apply (intervalIntegral.abs_integral_le_integral_abs hs).trans
  refine (integral_comparison_ae hs (int_abs (hi.sub hw))
    (intervalIntegral.intervalIntegrable_const (2*D)) ?_).trans_eq ?_
  · rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hd le_rfl) (near h hf ht)
  · rw [intervalIntegral.integral_const,smul_eq_mul,mul_comm]

#print axioms skewInt
#print axioms weightInt
#print axioms near
#print axioms replace
end EHReflect.Moments.Fold
