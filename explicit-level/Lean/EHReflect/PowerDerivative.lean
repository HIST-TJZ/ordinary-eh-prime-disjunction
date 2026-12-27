import EHReflect.PowerProfile

/-! The derivative at zero is unchanged by the moving cutoff.
The full range of real prefix coordinates is covered. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Filter Topology Moments

def powerSlope (j : ℕ) (y : ℝ) := (j:ℝ) * y^(j-1)
def mainPower (j : ℕ) (M : ℝ) (t : Parts) := powerSlope j (firstVal t) * M

variable {X j : ℕ} {h y B : ℝ}

theorem slope_cont (j : ℕ) : Continuous (powerSlope j) :=
  continuous_const.mul (continuous_id.pow _)

theorem slope_deriv (j : ℕ) (hh : 0 < h) (hy : 2*h < y) :
    deriv (shortPower j y h) 0 = - powerSlope j y := by
  have hd : HasDerivAt (complete j y) (-powerSlope j y) 0 := by
    simpa only [complete,powerSlope,sub_zero,mul_neg_one] using
      (((hasDerivAt_id' (0:ℝ)).const_sub y).pow j)
  apply HasDerivAt.deriv (hd.congr_of_eventuallyEq ?_)
  have ht : 0 < y-2*h := by linarith
  filter_upwards [gt_mem_nhds ht] with x hx
  have h₁ : 3/2 ≤ (y-x)/h := (le_div_iff₀ hh).mpr (by linarith)
  simp only [shortPower,shortPart,complete,clipTail_zero h₁,sub_zero,mul_one]

theorem slope_error (hw : Window X (pre X)) (hh : 0 < h)
    (hy : 2*h < y) (hy' : y ≤ 1) (hc : SmoothCost 6 B (shortPower j y h)) :
    |Test.norm X (Lane.linear (shortPower j y h)) - powerSlope j y| ≤
      70*B * (Real.log (pre X)/Real.log X) := by
  have he := hw.single_error (k:=0) (short_ends j hh hy') hc (x:=0) le_rfl
  rw [slope_deriv _ hh hy,← sub_eq_add_neg,mul_div_assoc] at he
  exact he

#print axioms slope_error
end EHReflect.Arithmetic
