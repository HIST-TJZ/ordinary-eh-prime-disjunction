import EHReflect.Differences
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed

/-!
Two successive half-axis limits in an arbitrary positive measure, possibly of infinite mass.
A pair of endpoint squares is never required.
-/
noncomputable section

namespace EHReflect
open MeasureTheory Filter Finset
open scoped Topology

variable {Ω : Type*}

def increments (f : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => f 0
  | n+1 => fun w => f (n+1) w - f n w

theorem increments_telescope (f : ℕ → Ω → ℝ) (w : Ω) (n : ℕ) :
    ∑ j ∈ range (n+1), increments f j w = f n w := by
  induction n with
  | zero => simp [increments]
  | succ n ih => rw [sum_range_succ, ih, increments]; ring

theorem increments_tsum (f : ℕ → Ω → ℝ) (w : Ω) (y : ℝ)
    (h : ∀ᶠ n in atTop, f n w = y) :
    ∑' j, increments f j w = y := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  have hs : Summable (fun j => increments f j w) := by
    apply summable_of_ne_finset_zero (s := range (N+1))
    intro j hj
    have hj' : N+1 ≤ j := le_of_not_gt (fun ht => hj (mem_range.mpr ht))
    cases j with
    | zero => omega
    | succ j =>
      simp only [increments, hN _ (by omega : N ≤ j+1), hN _ (by omega : N ≤ j), sub_self]
  apply tendsto_nhds_unique hs.tendsto_sum_tsum_nat
  apply tendsto_nhds_of_eventually_eq
  filter_upwards [eventually_ge_atTop (N+1)] with j hj
  cases j with
  | zero => omega
  | succ j =>
    rw [increments_telescope, hN j (by omega)]

variable [MeasurableSpace Ω]

def StepsSummable (μ : Measure Ω) (f : ℕ → Ω → ℝ) : Prop :=
  Summable fun n => ∫ w, ‖f (n+1) w - f n w‖ ∂μ

theorem stepsSummable_of_decay {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    {r C : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n, (∫ w, ‖f (n+1) w - f n w‖ ∂μ) ≤ C*r^n) :
    StepsSummable μ f := by
  unfold StepsSummable
  exact Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) h
    ((summable_geometric_of_lt_one hr hr').mul_left C)

theorem integral_of_stabilizing {μ : Measure Ω} (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    {c : ℝ} (hc : c ≠ 0)
    (hconst : ∀ n, (∫ w, f n w ∂μ) = c)
    (hs : StepsSummable μ f)
    (hlim : ∀ᵐ w ∂μ, ∀ᶠ n in atTop, f n w = g w) :
    (∫ w, g w ∂μ) = c := by
  have hi : ∀ n, Integrable (f n) μ := by
    intro n
    by_contra hh
    exact hc ((hconst n).symm.trans (integral_undef hh))
  have hii : ∀ j, Integrable (increments f j) μ := by
    rintro (_|j)
    · exact hi 0
    · exact (hi (j+1)).sub (hi j)
  have hss : Summable (fun n => ∫ w, ‖increments f n w‖ ∂μ) := by
    rw [← summable_nat_add_iff 1]
    exact hs
  have haa := integral_tsum_of_summable_integral_norm hii hss
  have hcc : (∫ w, ∑' n, increments f n w ∂μ) = (∫ w, g w ∂μ) := by
    apply integral_congr_ae
    filter_upwards [hlim] with w hw
    exact increments_tsum f w _ hw
  rw [← hcc, ← haa, tsum_eq_single 0]
  · exact hconst 0
  · intro n hn
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      simp only [increments, integral_sub (hi (n+1)) (hi n), hconst, sub_self]

theorem diff_eventually (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ)
    (h : ∀ x, ∀ᶠ n in atTop, f n x = g x) (l : List ℝ) (x : ℝ) :
    ∀ᶠ n in atTop, diff l (f n) x = diff l g x := by
  induction l generalizing x with
  | nil => exact h x
  | cons a l ih =>
    filter_upwards [ih x, ih (x+a)] with n h₁ h₂
    exact congrArg₂ (· - ·) h₁ h₂

theorem Q_eventually (f : ℕ → ℝ → ℝ)
    (h : ∀ x, ∀ᶠ n in atTop, f n x = half x) (l : List ℝ) :
    ∀ᶠ n in atTop, Q (f n) l = Q half l :=
  diff_eventually f half h l 0

def rankOne (l : List ℝ) : ℝ := if l.length = 1 then 1 else 0

theorem Q_half_rankOne {l : List ℝ} (h : l.sum = 1) (ho : Odd l.length) :
    Q half l = 1/2 * rankOne l := by
  rw [Q_half_odd l h ho]
  unfold rankOne
  split <;> ring

theorem two_limits_mass (μ : Measure Ω) (A C : Ω → List ℝ)
    (f : ℕ → ℝ → ℝ) (hf : ∀ x, ∀ᶠ n in atTop, f n x = half x)
    (hodd : ∀ᵐ w ∂μ, (A w).sum = 1 ∧ Odd (A w).length ∧
                        (C w).sum = 1 ∧ Odd (C w).length)
    (hmain : ∀ i j, (∫ w, Q (f i) (A w) * Q (f j) (C w) ∂μ) = 1)
    (hsA : ∀ j, StepsSummable μ (fun i w => Q (f i) (A w) * Q (f j) (C w)))
    (hsC : StepsSummable μ (fun j w => 1/2 * rankOne (A w) * Q (f j) (C w))) :
    (∫ w, rankOne (A w) * rankOne (C w) ∂μ) = 4 := by
  have hfirst (j : ℕ) :
      (∫ w, 1/2 * rankOne (A w) * Q (f j) (C w) ∂μ) = 1 := by
    apply integral_of_stabilizing (fun i w => Q (f i) (A w) * Q (f j) (C w))
      _ one_ne_zero (fun i => hmain i j) (hsA j)
    filter_upwards [hodd] with w hw
    filter_upwards [Q_eventually f hf (A w)] with i hi
    rw [hi, Q_half_rankOne hw.1 hw.2.1]
  have hfinal : (∫ w, (1/4 : ℝ) * (rankOne (A w) * rankOne (C w)) ∂μ) = 1 := by
    apply integral_of_stabilizing (fun j w => 1/2 * rankOne (A w) * Q (f j) (C w))
      _ one_ne_zero hfirst hsC
    filter_upwards [hodd] with w hw
    filter_upwards [Q_eventually f hf (C w)] with j hj
    rw [hj, Q_half_rankOne hw.2.2.1 hw.2.2.2]
    ring
  rw [integral_const_mul] at hfinal
  linarith

theorem no_pair_mass_zero (μ : Measure Ω) (A C : Ω → List ℝ)
    (hn : ∀ᵐ w ∂μ, ¬ ((A w).length = 1 ∧ (C w).length = 1)) :
    (∫ w, rankOne (A w) * rankOne (C w) ∂μ) = 0 := by
  apply integral_eq_zero_of_ae
  filter_upwards [hn] with w hw
  unfold rankOne
  by_cases h : (A w).length = 1
  · rw [if_neg (fun h' => hw ⟨h,h'⟩),mul_zero]
    rfl
  · rw [if_neg h,zero_mul]
    rfl

#print axioms two_limits_mass
#print axioms no_pair_mass_zero
end EHReflect
