import EHReflect.DyadicScales
import EHReflect.SmoothCosts
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! A fixed smooth cutoff, repeatedly halved. The transition is strictly
inside the allowed band, so no derivative at a boundary needs to be inferred. -/
noncomputable section
namespace EHReflect.Four
open MeasureTheory Set Filter Real
open scoped ContDiff Topology

theorem zero_deriv_tail {b : ℝ} {G : ℝ → ℝ}
    (h : ∀ x, b < x → G x = 0) (x : ℝ) (hx : b < x) : deriv G x = 0 := by
  have he : G =ᶠ[𝓝 x] (fun _ => 0) := (lt_mem_nhds hx).mono fun y hy => h y hy
  rw [he.deriv_eq,deriv_const]

theorem zero_deriv_head {b : ℝ} {G : ℝ → ℝ}
    (h : ∀ x, x < b → G x = 0) (x : ℝ) (hx : x < b) : deriv G x = 0 := by
  have he : G =ᶠ[𝓝 x] (fun _ => 0) := (gt_mem_nhds hx).mono fun y hy => h y hy
  rw [he.deriv_eq,deriv_const]

theorem continuous_bound_right {b : ℝ} {G : ℝ → ℝ} (hc : Continuous G)
    (h : ∀ x, b < x → G x = 0) : ∃ C : ℝ, ∀ x, 0 ≤ x → |G x| ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=b)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0,?_⟩
  intro x hx
  rcases le_or_gt x b with h₁|h₁
  · rw [← Real.norm_eq_abs]
    exact (hC x ⟨hx,h₁⟩).trans (le_max_left _ _)
  · rw [h _ h₁,abs_zero]; exact le_max_right _ _

theorem smooth_cost {b : ℝ} {G : ℝ → ℝ} (hc : ContDiff ℝ ∞ G)
    (h : ∀ x, b < x → G x = 0) (k : ℕ) : ∃ B, SmoothCost k B G := by
  induction k generalizing G with
  | zero =>
    obtain ⟨C,hC⟩ := continuous_bound_right hc.continuous h
    exact ⟨C,hc.continuous,hC⟩
  | succ k ih =>
    obtain ⟨C,hC⟩ := continuous_bound_right hc.continuous h
    obtain ⟨hd,hg⟩ := contDiff_infty_iff_deriv.mp hc
    obtain ⟨D,hD⟩ := ih hg (zero_deriv_tail h)
    exact ⟨max C D,fun x hx => (hC x hx).trans (le_max_left _ _),deriv G,
      fun x => (hd x).hasDerivAt,hD.mono (le_max_right _ _)⟩

def turn (t : ℝ) := t * Real.smoothTransition (t-1/2)
def gain (t : ℝ) := turn (2*t)/2 - turn t
def location (η v : ℝ) := (1/2 - v)/η
def profile (η v : ℝ) := η * turn (location η v)
def approximant (n : ℕ) := profile (width n)

theorem turn_zero {t : ℝ} (h : t ≤ 1/2) : turn t = 0 := by
  rw [turn,Real.smoothTransition.zero_of_nonpos (by linarith : t-1/2 ≤ 0),mul_zero]

theorem turn_linear {t : ℝ} (h : 3/2 ≤ t) : turn t = t := by
  rw [turn,Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ t-1/2),mul_one]

theorem turn_smooth : ContDiff ℝ ∞ turn :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem gain_smooth : ContDiff ℝ ∞ gain :=
  ((turn_smooth.comp (contDiff_const.mul contDiff_id)).div_const _).sub turn_smooth

theorem gain_left (x : ℝ) (hx : x < 1/4) : gain x = 0 := by
  rw [gain,turn_zero (by linarith : 2*x ≤ 1/2),turn_zero (by linarith : x ≤ 1/2)]
  ring

theorem gain_right (x : ℝ) (hx : 3/2 < x) : gain x = 0 := by
  rw [gain,turn_linear (by linarith : 3/2 ≤ 2*x),turn_linear hx.le]
  ring

theorem profile_smooth (η : ℝ) : ContDiff ℝ ∞ (profile η) :=
  contDiff_const.mul (turn_smooth.comp ((contDiff_const.sub contDiff_id).div_const _))

theorem profile_zero {η v : ℝ} (h : 0 < η) (hv : 1/2-η/2 ≤ v) :
    profile η v = 0 := by
  have hx : location η v ≤ 1/2 := (div_le_iff₀ h).mpr (by linarith)
  rw [profile,turn_zero hx,mul_zero]

theorem profile_linear {η v : ℝ} (h : 0 < η) (hv : v ≤ 1/2-3*η/2) :
    profile η v = 1/2-v := by
  have hx : 3/2 ≤ location η v := (le_div_iff₀ h).mpr (by linarith)
  rw [profile,turn_linear hx,location,mul_div_cancel₀ _ h.ne']

theorem approximant_cost (n k : ℕ) : ∃ B, SmoothCost k B (approximant n) := by
  apply smooth_cost (b:=1/2) (profile_smooth _)
  intro x hx
  exact profile_zero (width_pos n) (by linarith [width_pos n])

theorem approximant_at_zero (n : ℕ) : HasDerivAt (approximant n) (-1) 0 := by
  have hh : (0:ℝ) < 1/2-3*width n/2 := by linarith [width_le n]
  apply ((hasDerivAt_id' (0:ℝ)).const_sub (1/2:ℝ)).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hh] with x hx
  exact profile_linear (width_pos _) hx.le

theorem approximant_limit (x : ℝ) : ∀ᶠ n in atTop, approximant n x = half x := by
  unfold half
  rcases le_or_gt (1/2) x with hx|hx
  · rw [max_eq_right (by linarith : 1/2-x ≤ 0)]
    exact Eventually.of_forall (fun n => profile_zero (width_pos n) (by linarith [width_pos n]))
  · rw [max_eq_left (by linarith : 0 ≤ 1/2-x)]
    filter_upwards [dy_zero.eventually (gt_mem_nhds (by linarith : 0 < 1/2-x))] with n hn
    exact profile_linear (width_pos n) (by unfold width; linarith)

theorem approximant_diff (n : ℕ) (x : ℝ) :
    approximant (n+1) x - approximant n x = width n * gain (location (width n) x) := by
  have hloc : location (width (n+1)) x = 2*location (width n) x := by
    rw [location,location,width_succ,div_div_eq_mul_div]
    ring
  rw [approximant,approximant,profile,profile,hloc,width_succ,gain]
  ring

#print axioms approximant_at_zero
#print axioms approximant_limit
end EHReflect.Four
