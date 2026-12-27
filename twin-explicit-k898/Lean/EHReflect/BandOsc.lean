import EHReflect.PrimeBand
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A uniform Riemann-sum argument for families of continuous tests. -/
noncomputable section
namespace EHReflect.Arithmetic.PrimeBand
open Filter Topology Set MeasureTheory

variable {a b c ε η : ℝ}

theorem integral_osc {f : ℝ → ℝ} (hf : Continuous f) (hab : a ≤ b)
    (h : ∀ x ∈ Set.Ioc a b, |f x - c| ≤ ε) :
    |(∫ x in a..b, f x) - (b-a)*c| ≤ (b-a)*ε := by
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b)
    (f:=fun t => f t - c) (C:=ε) (by
      rw [uIoc_of_le hab]
      exact fun x hx => (Real.norm_eq_abs _).trans_le (h x hx))
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab),mul_comm ε] at hh
  exact hh

variable {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℝ → ℝ}

def Approx (K : Set α) (f : α → ℝ → ℝ) (ε a b : ℝ) :=
  ∀ η : ℝ, 0 < η → ∀ᶠ X in atTop, ∀ u ∈ K,
    |integral X a b (f u) - (∫ x in a..b, f u x)| ≤ ε*(b-a) + η

theorem Approx.join (hf : Continuous (Function.uncurry f)) (hab : a ≤ b) (hbc : b ≤ c)
    (h : Approx K f ε a b) (g : Approx K f ε b c) : Approx K f ε a c := by
  intro η hη
  filter_upwards [h _ (half_pos hη),g _ (half_pos hη)] with X ha hb
  intro u hu
  have hi : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  rw [← sum_split _ hab hbc,← intervalIntegral.integral_add_adjacent_intervals
    (hi.intervalIntegrable a b) (hi.intervalIntegrable b c),add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add (ha u hu) (hb u hu)).trans (le_of_eq (by ring)))

theorem approx_of_small (he : OrdinaryEH) (hf : Continuous (Function.uncurry f))
    (hk : IsCompact K) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (h : ∀ u ∈ K, ∀ x ∈ Set.Ioc a b, |f u x - f u a| ≤ ε/2) :
    Approx K f ε a b := by
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn
    (show Continuous (fun u => f u a) from hf.comp (continuous_id.prodMk continuous_const)).continuousOn
  have ht := mass_limit he ha hb hab
  have hd : Tendsto (fun X => mass X a b * (ε/2) + |mass X a b - (b-a)| * C +
      (b-a)*(ε/2)) atTop (𝓝 (ε*(b-a))) := by
    convert (((ht.mul_const (ε/2)).add ((ht.sub_const (b-a)).abs.mul_const C)).add_const
      ((b-a)*(ε/2))) using 2
    simp only [sub_self,abs_zero,zero_mul]
    ring
  intro η hη
  filter_upwards [hd.eventually (gt_mem_nhds (lt_add_of_pos_right (ε*(b-a)) hη))] with X hx
  intro u hu
  have hi : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
  have hu' : |f u a| ≤ C := by simpa using hc u hu
  refine (abs_sub_le _ ((b-a)*f u a) _).trans ?_
  refine (add_le_add ((abs_sub_le _ (mass X a b*f u a) _).trans
    (add_le_add (oscillation (h u hu) X) ?_))
    (show |(b-a)*f u a - (∫ x in a..b, f u x)| ≤ (b-a)*(ε/2)
      by rw [abs_sub_comm]; exact integral_osc hi hab (h u hu))).trans hx.le
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left hu' (abs_nonneg _)

#print axioms approx_of_small
end EHReflect.Arithmetic.PrimeBand
