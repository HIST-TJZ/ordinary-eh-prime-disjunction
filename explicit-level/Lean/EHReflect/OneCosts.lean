import EHReflect.OneLevel
import EHReflect.CrossCheck

/-! A single set of real constants, determined only by the smooth
functions and the elementary bounds, works for every counterexample
sequence, every resolution, and every distribution hypothesis. -/
noncomputable section
namespace EHReflect.Resolution
open Short Limit Filter Topology Arithmetic Path

structure Costs where
  cap : ℝ
  base : ℝ
  two : ℝ
  three : ℝ
  half : ℕ → ℝ
  hcap : ShieldBound cap
  hbase : ∀ b : ℝ, 0 < b → ShortProfile base b b baseSieve
  htwo : ReverseCost 2 two
  hthree : ReverseCost 3 three
  hhalf : ∀ j, ShortProfile (half j) 1 (1/2-Four.width j/2) (Four.approximant j)

theorem costs_exist : Nonempty Costs := by
  obtain ⟨C,hC⟩ := shield_exists
  obtain ⟨B,hB⟩ := base_profile
  obtain ⟨D,hD⟩ := reverse_cost 2
  obtain ⟨E,hE⟩ := reverse_cost 3
  choose H hH using approx_profile
  exact ⟨C,B,D,E,H,hC,hB,hD,hE,hH⟩

namespace Costs
variable (c : Costs)

def amount : ℝ :=
  max (sqConst c.base) (max (4*c.cap^2)
    (max (2*envelopeRate c.two c.cap) (2*envelopeRate c.three c.cap)))

theorem base_le : sqConst c.base ≤ c.amount := le_max_left _ _
theorem cap_le : 4*c.cap^2 ≤ c.amount := le_max_of_le_right (le_max_left _ _)
theorem two_le : 2*envelopeRate c.two c.cap ≤ c.amount :=
  le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
theorem three_le : 2*envelopeRate c.three c.cap ≤ c.amount :=
  le_max_of_le_right (le_max_of_le_right (le_max_right _ _))

def rates : Rates where
  A := c.amount
  nn := le_trans (by positivity) c.cap_le
  thirdCost := fun m => 3*(sqConst c.base / width m)*(c.cap/(1/64)*4)+1
  pairCost := fun j k =>
    pairBudget (c.half j) c.cap (edge j k) + pairBudget (c.half k) c.cap (edge j k)

theorem mean_bound {u : Ultrafilter ℕ} {S : ℕ → ℕ} (hS : Tendsto S u atTop)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    0 ≤ common u S b ∧ common u S b ≤ c.amount/b := by
  obtain ⟨_,_,hm⟩ := common_limit u S hS
  have he := (hm b hb hb').2
  have hh : ∀ᶠ i in (u : Filter ℕ), paired (S i) b baseSieve ≤ sqConst c.base/b := by
    filter_upwards [hS.eventually window_eventual,hS.eventually (scaled_eventual hb)] with i hw hv
    exact (paired_bounds (k:=0) hw hb hb' hv.1 hv.2 base_ends
      (lower_cost (c.hbase 1 one_pos).small)).2
  exact ⟨(hm b hb hb').1.1,(le_of_tendsto he hh).trans
    (div_le_div_of_nonneg_right c.base_le hb.le)⟩

#print axioms mean_bound
#print axioms rates
end Costs

def constants : Costs := Classical.choice costs_exist
def anchor : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
def index : ℕ := cutoff Label anchor constants.rates

theorem refutation : Refutes Label anchor constants.rates index :=
  cutoff_refutes _ _ _

#print axioms refutation
end EHReflect.Resolution
