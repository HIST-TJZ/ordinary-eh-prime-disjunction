import EHReflect.MirrorShift

/-! The same high-rank bound covers the symmetrized first profile. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {β : Type*} {ρ α : ℝ} {r j k J : ℕ}

theorem high_pair {w : Pair} (hρ : 0 < ρ) (hw : ρ ≤ Limit.inner w)
    (hx : r < (first w).length ∨ r < (last w).length) (j k : ℕ) :
    |blend j k w| ≤ high ρ r first last w + high ρ r last first w := by
  rw [blend,abs_mul]
  have hu := symQ j w.1.2 (le_refl 0)
  have hv := approximant_Q k w.2.2 (le_refl 0)
  have hm : |Q (sym j) (first w)| * |Q (approximant k) (last w)| ≤
      2^(first w).length*2^(last w).length := mul_le_mul hu hv (abs_nonneg _) (by positivity)
  apply hm.trans
  rcases le_total (first w).length (last w).length with h|h
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    have hl : r ≤ (last w).length := by omega
    exact (mul_le_mul_of_nonneg_right hp (by positivity)).trans
      ((high_ge reverseFacing hρ hw hl).trans (le_add_of_nonneg_left (high_nn _ _ _ _ _)))
  · have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
    have hl : r ≤ (first w).length := by omega
    exact (mul_le_mul_of_nonneg_left hp (by positivity)).trans
      ((high_ge forwardFacing hρ hw hl).trans (le_add_of_nonneg_right (high_nn _ _ _ _ _)))

theorem low_pair (hr : r ≤ maxRank α) {w : Pair}
    (hl : (first w).length ≤ r) (hl' : (last w).length ≤ r) (j k : ℕ) :
    |blend j k w| ≤ maxMixed α := by
  rw [blend,abs_mul]
  exact mul_le_mul ((symQ j w.1.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hl.trans hr)))
    ((approximant_Q k w.2.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hl'.trans hr))) (abs_nonneg _) (by positivity)

theorem point (hr : r ≤ maxRank α) (j k J : ℕ) (w : Pair) :
    let d := gap j k J
    blend j k w - {w | Retain d w}.indicator (blend j k) w ≤
      small j k J w + maxMixed α * (lost d r first w + lost d r last w) +
        (high d r first last w + high d r last first w) := by
  intro d
  have hp := (maxMixed_pos α).le
  have h₀ := mul_nonneg hp (add_nonneg (lost_nn d r first w) (lost_nn d r last w))
  have h₁ := add_nonneg (high_nn d r first last w) (high_nn d r last first w)
  by_cases hw : d ≤ Limit.inner w
  · have hx : small j k J w = 0 :=
      indicator_of_not_mem (show w ∉ {w | Limit.inner w < gap j k J} from not_lt.mpr hw) _
    rw [hx,zero_add]
    by_cases ho : Retain d w
    · rw [indicator_of_mem (show w ∈ {w | Retain d w} from ho),sub_self]
      exact add_nonneg h₀ h₁
    rw [indicator_of_not_mem (show w ∉ {w | Retain d w} from ho),sub_zero]
    apply (le_abs_self _).trans
    by_cases hl : (first w).length ≤ r ∧ (last w).length ≤ r
    · exact (low_pair hr hl.1 hl.2 j k).trans
        ((le_mul_of_one_le_right hp (lost_one hw ho hl.1 hl.2)).trans (le_add_of_nonneg_right h₁))
    exact (high_pair (gap_range _ _ _).1 hw (by omega) j k).trans (le_add_of_nonneg_left h₀)
  · have hx : small j k J w = |blend j k w| :=
      indicator_of_mem (show w ∈ {w | Limit.inner w < gap j k J} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))

theorem remainder (hr : r ≤ maxRank α) {q : Row β Pair} (hp : q.Pos)
    (j k J : ℕ) :
    let d := gap j k J
    q.eval (blend j k) - (trim d q).eval (blend j k) ≤
      q.eval (small j k J) + maxMixed α *
        (q.mass (discarded d r first) + q.mass (discarded d r last)) +
        (q.eval (high d r first last) + q.eval (high d r last first)) := by
  intro d
  rw [trim_eval,← eval_sub,Row.mass,Row.mass,← Row.add,← Row.smul,← Row.add,← Row.add,← Row.add]
  exact Row.mono hp fun _ _ => point hr j k J _

#print axioms high_pair
#print axioms point
#print axioms remainder

end EHReflect.Resolution.Mirror
