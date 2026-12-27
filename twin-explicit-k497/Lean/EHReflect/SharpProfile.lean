import EHReflect.SharpGain
import EHReflect.SharpOpen
import EHReflect.MarkTotal

/-! Profile derivatives paid at the true physical scale. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four SizedLimit

theorem first (n : ℕ) : SmoothCost 1 26 (approximant n) := by
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  refine ⟨fun _ hx => (approximant_le n hx).trans (by norm_num),
    fun x => -deriv turn (location (Four.width n) x),?_,?_,?_⟩
  · intro x
    have he := ((hd (location (Four.width n) x)).hasDerivAt.comp x
      (loc_deriv (Four.width n) x)).const_mul (Four.width n)
    convert he using 1
    have := Four.width_pos n
    field_simp
    ring
  · exact (hc.continuous.comp (continuous_iff_continuousAt.mpr fun x =>
      (loc_deriv (Four.width n) x).continuousAt)).neg
  · intro x _
    rw [abs_neg]
    exact (turn_bounds _).1.trans (by norm_num)

def second (j : ℕ) : ℝ := 126 / Four.width j

theorem two (n : ℕ) : SmoothCost 2 (second n) (approximant n) := by
  have hp := Four.width_pos n
  have hv : 4 ≤ second n := (le_div_iff₀ hp).mpr (by linarith only [Four.width_le n])
  obtain ⟨hd,hc⟩ := contDiff_infty_iff_deriv.mp turn_smooth
  obtain ⟨hd',hc'⟩ := contDiff_infty_iff_deriv.mp hc
  refine ⟨fun _ hx => (approximant_le n hx).trans ((by norm_num : (1:ℝ) ≤ 4).trans hv),
    fun x => -deriv turn (location (Four.width n) x),?_,?_,
    fun x => deriv (deriv turn) (location (Four.width n) x) / Four.width n,?_,?_,?_⟩
  · intro x
    have he := ((hd (location (Four.width n) x)).hasDerivAt.comp x
      (loc_deriv (Four.width n) x)).const_mul (Four.width n)
    convert he using 1
    field_simp
    ring
  · intro x _
    rw [abs_neg]
    exact (turn_bounds _).1.trans hv
  · intro x
    convert (((hd' (location (Four.width n) x)).hasDerivAt.comp x
      (loc_deriv (Four.width n) x))).neg using 1
    ring
  · exact (hc'.continuous.comp (continuous_iff_continuousAt.mpr fun x =>
      (loc_deriv (Four.width n) x).continuousAt)).div_const _
  · intro x _
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (turn_bounds _).2 hp.le

theorem scaled_price {r : ℝ} {n : ℕ} (h : 5*r ≤ Four.width n) :
    r*second n ≤ 26 := by
  rw [second,← mul_div_assoc,div_le_iff₀ (Four.width_pos n)]
  linarith only [h,Four.width_pos n]

#print axioms first
#print axioms two
#print axioms scaled_price
end EHReflect.Resolution.Sharp
