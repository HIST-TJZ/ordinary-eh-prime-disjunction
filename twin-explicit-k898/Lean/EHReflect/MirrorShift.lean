import EHReflect.MirrorPoint
import EHReflect.MirrorTail

/-! A uniform small error for the self-selected shift of each actual list. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {β : Type*} {j k J : ℕ} {e : ℝ} {g : ℝ → ℝ}

def small (j k J : ℕ) : Pair → ℝ :=
  {w | Limit.inner w < gap j k J}.indicator fun w => |blend j k w|

theorem shiftPoint (hg : ∀ x, HasDerivAt (approximant j) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4)
    (w : Pair) (hw : |(first w).sum-1| ≤ e) (k J : ℕ) :
    small j k J w ≤ absPair j k J w +
      ∫ t in (-e)..e, displaced g k (gap j k J) t w := by
  by_cases h : Limit.inner w < gap j k J
  · have ht := show w ∈ {v | Limit.inner v < gap j k J} from h
    simp only [small,absPair,displaced,indicator_of_mem ht,blend,mixed,abs_mul]
    rw [intervalIntegral.integral_mul_const,← add_mul]
    exact mul_le_mul_of_nonneg_right (compare hg hc he he' _ hw) (abs_nonneg _)
  · have ht := show w ∉ {v | Limit.inner v < gap j k J} from h
    simp only [small,absPair,displaced,indicator_of_not_mem ht,intervalIntegral.integral_zero,
      add_zero,le_refl]

theorem shiftRow {R : Row β Pair} {C : ℝ}
    (hg : ∀ x, HasDerivAt (approximant j) (g x) x)
    (hc : Continuous g) (he : 0 < e) (he' : e ≤ 1/4) (hp : R.Pos)
    (hs : Holds R (fun w => |(first w).sum-1| ≤ e))
    (h : ∀ t ∈ Icc (-e) e, R.eval (displaced g k (gap j k J) t) ≤ C) :
    R.eval (small j k J) ≤ R.eval (absPair j k J) + 2*e*C := by
  refine le_trans ?_ (add_le_add_left
    (interleave R _ (displacedContinuous hc k (gap j k J)) he h) _)
  rw [← Row.add]
  apply sum_le_sum
  intro b hb
  by_cases hw : R.w b = 0
  · rw [hw,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (shiftPoint hg hc he he' _ (hs b hb hw) k J) (hp b hb)

theorem selectShift (C : ℝ) (j k : ℕ) :
    ∃ e : ℝ, 0 < e ∧ e ≤ 1/4 ∧ e ≤ edge j k/8 ∧ 2*e*C ≤ 1/16 := by
  have hp := edge_pos j k
  let e := min (1/4:ℝ) (min (edge j k/8) (1/(32*(|C|+1))))
  have he : 0 < e := by unfold e; positivity
  refine ⟨e,he,min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),?_⟩
  have hx : e ≤ 1/(32*(|C|+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hu := (le_div_iff₀ (by positivity : 0 < 32*(|C|+1))).mp hx
  have hv := mul_le_mul_of_nonneg_left (le_abs_self C) he.le
  linarith only [hu,hv,he]

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem genuineTail (j k J : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (hu : 2*d ≤ edge j k/2)
    (hp : ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched d).Pos)
    (hs : unitRows u (fun i => (board (S i)).switched d) first) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched d).eval (small j k J) ≤
      ((board (S i)).switched d).eval (absPair j k J) + 1/16 := by
  obtain ⟨g,C,hg,hc,hh⟩ := allShifts j k J he hS hX hd hd' hu
  obtain ⟨e,h₁,h₂,h₃,h₄⟩ := selectShift C j k
  filter_upwards [hp,hs e h₁,hh] with i hi hsi hhi
  exact (shiftRow hg hc h₁ h₂ hi hsi
    (fun z hz => hhi z ((abs_le.mpr hz).trans h₃))).trans (add_le_add_left h₄ _)

#print axioms shiftRow
#print axioms selectShift
#print axioms genuineTail

end EHReflect.Resolution.Mirror
