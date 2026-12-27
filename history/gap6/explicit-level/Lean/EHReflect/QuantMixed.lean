import EHReflect.QuantCompact

/-! Explicit cost of discarding even columns from mixed profile sums. -/
noncomputable section
namespace EHReflect.Resolution
open Filter Topology MeasureTheory Limit Four Set Finset

theorem approximant_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : |approximant n x| ≤ 1 := by
  have hp := Four.width_pos n
  by_cases h : location (Four.width n) x ≤ 1/2
  · rw [approximant,Four.profile,turn_zero h,mul_zero,abs_zero]
    exact zero_le_one
  have hd : 0 < location (Four.width n) x := by linarith only [h]
  rw [approximant,Four.profile,turn,← mul_assoc]
  have he : Four.width n * location (Four.width n) x = 1/2-x := by
    rw [location,mul_div_cancel₀ _ hp.ne']
  rw [abs_of_nonneg (mul_nonneg (mul_pos hp hd).le (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_right (mul_pos hp hd).le (Real.smoothTransition.le_one _)).trans
    (he.le.trans (by linarith only [hx]))

theorem approximant_Q (n : ℕ) {l : Parts} (hl : posList l) {x : ℝ} (hx : 0 ≤ x) :
    |diff l (approximant n) x| ≤ 2^l.length := by
  induction l generalizing x with
  | nil => simpa using approximant_le n hx
  | cons t l ih =>
    obtain ⟨ht,hl'⟩ := List.forall_mem_cons.mp hl
    rw [diff_cons,List.length_cons,pow_succ,mul_two]
    exact (abs_sub _ _).trans (add_le_add (ih hl' hx) (ih hl' (add_nonneg hx ht.le)))

def maxRank (ρ : ℝ) := ⌈2/ρ⌉₊
def maxMixed (ρ : ℝ) : ℝ := 2^maxRank ρ * 2^maxRank ρ

theorem maxMixed_pos (ρ : ℝ) : 0 < maxMixed ρ := by unfold maxMixed; positivity

def removed (ρ : ℝ) (a : Pair → Parts) : Set Pair :=
  {w | ρ ≤ inner w ∧ Even (a w).length}

variable {β : Type*} {u : Ultrafilter ℕ} {R : ℕ → Row β Pair}
    {r : Row β Pair} {ρ B : ℝ} {a c : Pair → Parts}

theorem mixed_bound {w : Pair} (j k : ℕ) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hr : ρ ≤ inner w) (h₁ : |(first w).sum-1| ≤ 1) (h₂ : |(last w).sum-1| ≤ 1) :
    |mixed j k w| ≤ maxMixed ρ := by
  obtain ⟨ha,hc⟩ := le_min_iff.mp hr
  have hx := rank_bound hρ hρ' (show (first w).sum ≤ 2 by linarith [(abs_le.mp h₁).2]) ha
  have hy := rank_bound hρ hρ' (show (last w).sum ≤ 2 by linarith [(abs_le.mp h₂).2]) hc
  rw [mixed,abs_mul]
  exact mul_le_mul ((approximant_Q j w.1.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hx))
    ((approximant_Q k w.2.2 (le_refl 0)).trans
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hy)) (abs_nonneg _) (by positivity)

theorem removed_point {w : Pair} {j k J : ℕ} (hw : |(first w).sum-1| ≤ 1)
    (hw' : |(last w).sum-1| ≤ 1) :
    let d := gap j k J
    mixed j k w - {w | Retain d w}.indicator (mixed j k) w ≤
      absPair j k J w + maxMixed d *
        ((removed d first).indicator (fun _ => (1:ℝ)) w +
         (removed d last).indicator (fun _ => (1:ℝ)) w) := by
  intro d
  have hp := (maxMixed_pos d).le
  have hg : 0 < d ∧ d < 1 := gap_range j k J
  by_cases hr : d ≤ inner w
  · have hx : absPair j k J w = 0 :=
      indicator_of_not_mem (show w ∉ {w | inner w < gap j k J} from not_lt.mpr hr) _
    rw [hx,zero_add]
    have hm := (le_abs_self _).trans (mixed_bound j k hg.1 hg.2.le hr hw hw')
    by_cases h : Retain d w
    · rw [indicator_of_mem (show w ∈ {w | Retain d w} from h),sub_self]
      exact mul_nonneg hp (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))
    rw [indicator_of_not_mem (show w ∉ {w | Retain d w} from h),sub_zero]
    apply hm.trans
    apply le_mul_of_one_le_right hp
    rcases Nat.even_or_odd (first w).length with ha|ha
    · rw [indicator_of_mem (show w ∈ removed d first from ⟨hr,ha⟩)]
      exact le_add_of_nonneg_right (indicator_nonneg (fun _ _ => zero_le_one) _)
    rcases Nat.even_or_odd (last w).length with hc|hc
    · rw [indicator_of_mem (show w ∈ removed d last from ⟨hr,hc⟩)]
      exact le_add_of_nonneg_left (indicator_nonneg (fun _ _ => zero_le_one) _)
    exact (h ⟨hr,ha,hc⟩).elim
  · have hx : absPair j k J w = |mixed j k w| :=
      indicator_of_mem (show w ∈ {w | inner w < gap j k J} from lt_of_not_ge hr) _
    rw [hx,indicator_of_not_mem (show w ∉ {w | Retain d w} from fun h => hr h.1),sub_zero]
    exact (le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg hp
      (add_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (indicator_nonneg (fun _ _ => zero_le_one) _))))

theorem trim_error (hp : r.Pos) (h₁ : Holds r (fun w => |(first w).sum-1| ≤ 1))
    (h₂ : Holds r (fun w => |(last w).sum-1| ≤ 1)) (j k J : ℕ) :
    let d := gap j k J
    r.eval (mixed j k) - (trim d r).eval (mixed j k) ≤
      r.eval (absPair j k J) + maxMixed d * (r.mass (removed d first) + r.mass (removed d last)) := by
  intro d
  rw [trim_eval,← eval_sub,Row.mass,Row.mass,← Row.add,← Row.smul,← Row.add]
  apply Finset.sum_le_sum
  intro i hi
  by_cases hw : r.w i = 0
  · simp [hw]
  exact mul_le_mul_of_nonneg_left (removed_point (j:=j) (k:=k) (J:=J)
    (h₁ i hi hw) (h₂ i hi hw)) (hp i hi)

#print axioms trim_error
end EHReflect.Resolution
