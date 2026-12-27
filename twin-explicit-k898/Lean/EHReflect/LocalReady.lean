import EHReflect.LocalSlope

/-! Uniform diagonal control for every available marked quotient at the true physical width. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

variable {X n p : ℕ} {a r : ℝ}

abbrev Bills (X : ℕ) (r : ℝ) (n : ℕ) :=
  Marked.Costs X r (approxPrice n) 26 (approximant n)

theorem estimate (hw : Window X (pre X)) (hz : Sized X 1)
    (ha' : a ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (hb : Bills X r n)
    (hl : 2 ≤ Four.width n*Real.log X) (hp : p ∈ points X a) :
    Test.norm X ((boost X a 1 (approximant n)).slot p) ≤ 32768/r := by
  simp only [boost,tilted]
  rcases mem_insert.mp hp with rfl|ht
  · rw [if_pos rfl]
    apply (SizedLimit.scaled hw hz (approx_explicit n).ends hb.smooth.shorten
      hb.low hb.limit).trans
    rw [div_one,le_div_iff₀ hr]
    norm_num [SizedLimit.cap]
    linarith only [hr',Four.width_le n]
  obtain ⟨h₀,h₁⟩ := upto_mem.mp ht
  rw [if_neg (prime_large _ _ _ h₀).ne_one,div_one]
  exact shifted hw hz (coord_range hw.log_pos h₀).1 (h₁.trans ha') hr hr'
    hb.smooth hb.limit hl

theorem ready (hw : Window X (pre X)) (hz : Sized X 1)
    (ha : 0 < a) (ha' : a ≤ r) (hr : 0 < r) (hr' : 5*r ≤ Four.width n)
    (hb : Bills X r n) (hl : 2 ≤ Four.width n*Real.log X) :
    (boost X a 1 (approximant n)).Ready X ((approxPrice n)^2)
      (a+2*(1/2-Four.width n/2)) (3*(32768/r)) := by
  have hu := boost_ready (approx_explicit n) hw hz ha
  refine ⟨hu.pts,hu.nn,hu.local_ctrl,hu.lower,?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (point_mass hw.log_pos ha)
    (by positivity : 0 ≤ (32768:ℝ)/r))
  rw [sum_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
    (estimate hw hz ha' hr hr' hb hl hp) (mul_nonneg (by positivity) (pulse_nn _ _ _))

#print axioms estimate
#print axioms ready

end EHReflect.Resolution.Localize
