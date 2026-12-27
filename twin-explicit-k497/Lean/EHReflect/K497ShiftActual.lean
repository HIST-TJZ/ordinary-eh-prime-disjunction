import EHReflect.K497ShiftTail

/-! A uniform small error for the self-selected shift of each actual list. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {β : Type*} {e : ℝ} {g : ℝ → ℝ}

def absPair : Pair→ℝ := {w|Limit.inner w<gap}.indicator fun w=>|Q narrow (first w)*Q broad (last w)|

theorem shiftPoint (hg : ∀ x, HasDerivAt (narrow) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4)
    (w : Pair) (hw : |(first w).sum-1| ≤ e) :
    small w ≤ absPair w +
      ∫ t in (-e)..e, displaced g gap t w := by
  by_cases h : Limit.inner w < gap
  · have ht := show w ∈ {v | Limit.inner v < gap} from h
    simp only [small,absPair,displaced,indicator_of_mem ht,blend,abs_mul]
    rw [intervalIntegral.integral_mul_const,← add_mul]
    exact mul_le_mul_of_nonneg_right (shiftCompare hg hc he he' _ hw) (abs_nonneg _)
  · have ht := show w ∉ {v | Limit.inner v < gap} from h
    simp only [small,absPair,displaced,indicator_of_not_mem ht,intervalIntegral.integral_zero,
      add_zero,le_refl]

theorem shiftRow {R : Row β Pair} {C : ℝ}
    (hg : ∀ x, HasDerivAt (narrow) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4) (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ e))
    (h : ∀ t ∈ Icc (-e) e, R.eval (displaced g gap t) ≤ C) :
    R.eval (small) ≤ R.eval (absPair) + 2*e*C := by
  refine le_trans ?_ (add_le_add_left
    (Mirror.interleave R _ (displacedContinuous hc gap) he h) _)
  rw [← Row.add]
  apply sum_le_sum
  intro b hb
  by_cases hw : R.w b = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (shiftPoint hg hc he he' _ (hs b hb hw) ) (hp b hb)

theorem selectShiftWide (C : ℝ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/4 ∧ e ≤ edge/8 ∧ 2*e*C ≤ 1/16 := by
  have hp := edge_pos
  let e := min (1/4:ℝ) (min (edge/8) (1/(32*(|C|+1))))
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  have hx : e ≤ 1/(32*(|C|+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hu := (le_div_iff₀ (by positivity : 0 < 32*(|C|+1))).mp hx
  have hv := mul_le_mul_of_nonneg_left (le_abs_self C) he.le
  linarith only [hu,hv,he]

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem genuineTailWide (he : EHAt (stride (edge)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (hu : 2*d ≤ edge/2)
    (hp : ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched d).Pos)
    (hs : unitRows u (fun i => (board (S i)).switched d) first) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched d).eval (small) ≤
      ((board (S i)).switched d).eval (absPair) + 1/16 := by
  obtain ⟨g,C,hg,hc,hh⟩ := allShiftsWide he hS hX hd hd' hu
  obtain ⟨e,h₁,h₂,h₃,h₄⟩ := selectShiftWide C
  filter_upwards [hp,hs e h₁,hh] with i hi hsi hhi
  exact (shiftRow hg hc h₁ h₂ hi hsi
    (fun z hz => hhi z ((abs_le.mpr hz).trans h₃))).trans (add_le_add_left h₄ _)

#print axioms shiftRow
#print axioms selectShiftWide
#print axioms genuineTailWide

end EHReflect.Resolution.K497
