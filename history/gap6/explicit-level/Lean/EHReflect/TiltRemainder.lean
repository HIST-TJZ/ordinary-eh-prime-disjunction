import EHReflect.TiltLow
import EHReflect.TiltHigh

/-! Separate even low-rank losses from the exponentially weighted high-rank error. -/
noncomputable section
namespace EHReflect.Resolution.Tilt
open Filter Topology MeasureTheory Limit Four Arithmetic Path Finset Set Tower

variable {β : Type*} {ρ α : ℝ} {r j k J : ℕ} {a : Pair → Parts}

def lost (ρ : ℝ) (r : ℕ) (a : Pair → Parts) :=
  (discarded ρ r a).indicator (fun _ => (1:ℝ))

theorem lost_nn (ρ : ℝ) (r : ℕ) (a : Pair → Parts) (w : Pair) :
    0 ≤ lost ρ r a w := indicator_nonneg (fun _ _ => zero_le_one) _

theorem lost_one {w : Pair} (hw : ρ ≤ inner w) (hx : ¬ Retain ρ w)
    (hl : (first w).length ≤ r) (hl' : (last w).length ≤ r) :
    1 ≤ lost ρ r first w + lost ρ r last w := by
  rcases Nat.even_or_odd (first w).length with ha|ha
  · rw [lost,indicator_of_mem (show w ∈ discarded ρ r first from ⟨hw,ha,hl⟩)]
    exact le_add_of_nonneg_right (lost_nn _ _ _ _)
  rcases Nat.even_or_odd (last w).length with hc|hc
  · have hm : lost ρ r last w = 1 :=
      indicator_of_mem (show w ∈ discarded ρ r last from ⟨hw,hc,hl'⟩) _
    rw [hm]
    exact le_add_of_nonneg_left (lost_nn _ _ _ _)
  exact (hx ⟨hw,ha,hc⟩).elim

theorem low_pair (hr : r ≤ maxRank α) {w : Pair}
    (hl : (first w).length ≤ r) (hl' : (last w).length ≤ r) (j k : ℕ) :
    |mixed j k w| ≤ maxMixed α := by
  rw [mixed,abs_mul]
  exact mul_le_mul ((approximant_Q j w.1.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hl.trans hr)))
    ((approximant_Q k w.2.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (hl'.trans hr))) (abs_nonneg _) (by positivity)

theorem point (hr : r ≤ maxRank α) (j k J : ℕ) (w : Pair) :
    let d := gap j k J
    mixed j k w - {w | Retain d w}.indicator (mixed j k) w ≤
      absPair j k J w + maxMixed α * (lost d r first w + lost d r last w) +
        (high d r first last w + high d r last first w) := by
  intro d
  have hp := (maxMixed_pos α).le
  have h₀ := mul_nonneg hp (add_nonneg (lost_nn d r first w) (lost_nn d r last w))
  have h₁ := add_nonneg (high_nn d r first last w) (high_nn d r last first w)
  by_cases hw : d ≤ inner w
  · have hx : absPair j k J w = 0 :=
      indicator_of_not_mem (show w ∉ {w | inner w < gap j k J} from not_lt.mpr hw) _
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
  · have hx : absPair j k J w = |mixed j k w| :=
      indicator_of_mem (show w ∈ {w | inner w < gap j k J} from lt_of_not_ge hw) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hw h.1),sub_zero]
    exact (le_abs_self _).trans ((le_add_of_nonneg_right h₀).trans (le_add_of_nonneg_right h₁))

theorem remainder (hr : r ≤ maxRank α) {q : Row β Pair} (hp : q.Pos)
    (j k J : ℕ) :
    let d := gap j k J
    q.eval (mixed j k) - (trim d q).eval (mixed j k) ≤
      q.eval (absPair j k J) + maxMixed α *
        (q.mass (discarded d r first) + q.mass (discarded d r last)) +
        (q.eval (high d r first last) + q.eval (high d r last first)) := by
  intro d
  rw [trim_eval,← eval_sub,Row.mass,Row.mass,← Row.add,← Row.smul,← Row.add,← Row.add,← Row.add]
  exact Row.mono hp fun _ _ => point hr j k J _

#print axioms remainder

end EHReflect.Resolution.Tilt
