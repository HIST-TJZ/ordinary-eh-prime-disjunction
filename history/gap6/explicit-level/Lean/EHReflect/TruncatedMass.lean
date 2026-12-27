import EHReflect.CubeBasic
import EHReflect.Eliminate
import EHReflect.BandSum
import Mathlib.Data.Complex.Exponential

/-! Rank-tilted mass on a simplex with all factors above a positive cutoff. -/
noncomputable section
namespace EHReflect
open MeasureTheory Finset Set Real

def rankTilt (a : ℝ) (i : ℕ) : ℝ := a^(i+1)
def refMass (m : ℕ) (u s a : ℝ) : ℝ := rankTotal m u s (rankTilt a) (fun _ => 1)

theorem mass_rank_bound {u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (n : ℕ) :
    s * natInt n u s (fun _ => 1) ≤ (Real.log (1/u))^n / n.factorial := by
  have ht := STest.const (n+1) 1
  rw [natInt_cube hu hs hs' ht (fun _ _ _ => rfl),← density_cube hu hu' n]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (cubeCell_integrable hu hs' ht) (density_test hu _).cube_integrable
  intro l
  unfold cubeCell sieveGate
  split
  · simp
  · exact density_nonneg hu l

theorem log_inv_nn {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) : 0 ≤ Real.log (1/u) :=
  Real.log_nonneg ((le_div_iff₀ hu).mpr (by simpa using hu'))

theorem mass_total_bound {u s a : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (ha : 0 ≤ a) (m : ℕ) :
    s * refMass m u s a ≤ a * Real.exp (a * Real.log (1/u)) := by
  unfold refMass rankTotal
  rw [mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.sum_le_exp_of_nonneg (mul_nonneg ha (log_inv_nn hu hu')) m) ha)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold rankTilt
  rw [mul_left_comm s]
  apply (mul_le_mul_of_nonneg_left (mass_rank_bound hu hu' hs hs' i) (pow_nonneg ha (i+1))).trans
  rw [pow_succ,mul_pow]
  exact le_of_eq (by ring)

theorem mass_nat_bound {u s : ℝ} (hu : 0 < u) (hu' : u ≤ 1)
    (hs : 0 ≤ s) (hs' : s ≤ 1) (a m : ℕ) :
    s * refMass m u s a ≤ (a:ℝ) * (1/u)^a := by
  have h := mass_total_bound hu hu' hs hs' (Nat.cast_nonneg a) m
  rwa [Real.exp_nat_mul,Real.exp_log (by positivity : 0 < 1/u)] at h

#print axioms mass_total_bound
end EHReflect
