import EHReflect.WeightedFee

/-! A simultaneous budget for every integer endpoint Y between
sqrt X and X. Only ordinary EH with fixed parameters is used. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Filter Topology

def endCost (k j X Y : ℕ) : ℝ :=
  if 0 < Y ∧ Real.log X ≤ 2*Real.log Y then weightedError Y k j / Y else 0

def endBudget (k j X : ℕ) :=
  (range (X+1)).sup' (by exact ⟨0,by simp⟩) (endCost k j X)

theorem endBudget_nn (k j X : ℕ) : 0 ≤ endBudget k j X := by
  refine le_trans ?_ (Finset.le_sup' (endCost k j X) (show 0 ∈ range (X+1) by simp))
  simp [endCost]

variable {k j X Y : ℕ}

theorem endBudget_apply (k j : ℕ) (h : 0 < Y) (hi : Y ≤ X) (hl : Real.log X ≤ 2*Real.log Y) :
    weightedError Y k j ≤ endBudget k j X * Y := by
  rw [← div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < Y)]
  refine le_trans ?_ (Finset.le_sup' (endCost k j X)
    (show Y ∈ range (X+1) from mem_range.mpr (by omega)))
  rw [endCost,if_pos ⟨h,hl⟩]

theorem endBudget_rapid (he : EHAt k) (j : ℕ) : Rapid (endBudget k j) := by
  intro A
  obtain ⟨C,hC,hE⟩ := he.divisor_weighted j (A+1)
  obtain ⟨Y₀,hY⟩ := eventually_atTop.1 (hE.and (eventually_ge_atTop 1))
  let Y₁ := Y₀+1
  filter_upwards [log_top.eventually (eventually_ge_atTop (2*Real.log Y₁)),
    log_top.eventually (eventually_ge_atTop (2*((4:ℝ)^A*C))),eventually_log_one] with X h₀ h₁ h₂
  have hL := logOne_pos X
  rw [abs_of_nonneg (endBudget_nn k j X),← le_div_iff₀ (pow_pos hL _)]
  apply Finset.sup'_le
  intro Y _
  rw [endCost]
  split
  case isFalse => positivity
  rename_i hy
  have hp : (0:ℝ) < Y := by exact_mod_cast hy.1
  have hly := hy.2
  have ha : Y₁ ≤ Y := by
    have hh := (Real.log_le_log_iff (show (0:ℝ)<Y₁ by unfold Y₁; positivity) hp).mp
      (by linarith only [h₀,hly])
    exact_mod_cast hh
  have hb := (hY Y (Nat.le_of_succ_le ha)).1
  have hl : 0 < Real.log Y := by linarith
  have hw := weightedError_nn Y k j
  rw [le_div_iff₀ (pow_pos hL _),div_mul_eq_mul_div,div_le_one hp]
  apply le_of_mul_le_mul_right _ hl
  have hu := pow_le_pow_left₀ hL.le (show logOne X ≤ 4*Real.log Y by unfold logOne; linarith) A
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hw) hl.le).trans ?_
  calc
    _ = (4:ℝ)^A * (weightedError Y k j * (Real.log Y)^(A+1)) := by
      rw [mul_pow,pow_succ]; ring
    _ ≤ (4:ℝ)^A*(C*Y) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ ≤ Y * Real.log Y := by
      rw [← mul_assoc,mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith only [h₁,hly]) hp.le

#print axioms endBudget_rapid
end EHReflect.Arithmetic
