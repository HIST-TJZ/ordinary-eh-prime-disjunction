import EHReflect.MirrorTranslated
import EHReflect.MirrorMain

/-! One short-tail budget shared by every sufficiently small translate of the same derivative. -/
noncomputable section
namespace EHReflect.Resolution.Mirror
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short

def displaced (g : ℝ → ℝ) (k : ℕ) (ρ t : ℝ) : Pair → ℝ :=
  {w | Limit.inner w < ρ}.indicator fun w => |diff (first w) g t * Q (approximant k) (last w)|

theorem displacedContinuous {g : ℝ → ℝ} (h : Continuous g) (k : ℕ) (ρ : ℝ) (w : Pair) :
    Continuous (fun t => displaced g k ρ t w) := by
  unfold displaced
  by_cases hw : Limit.inner w < ρ
  · simp only [indicator_of_mem (show w ∈ {w | Limit.inner w < ρ} from hw)]
    exact ((diff_cont (l:=fun _ : ℝ => first w) continuous_const h continuous_id).mul continuous_const).abs
  · simp only [indicator_of_not_mem (show w ∉ {w | Limit.inner w < ρ} from hw)]
    exact continuous_const

theorem displacedCount {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (X : ℕ)
    (g : ℝ → ℝ) (k : ℕ) (ρ t : ℝ) :
    ((board X).switched d).eval (displaced g k ρ t) =
      (Mode.reverse false d).count (board X) (pairTail X ρ (fun x => g (x+t)) (approximant k)) := by
  let f := fun x z : Parts => if min (least x) (least z) < ρ then
      |Q (fun a => g (a+t)) x * Q (approximant k) z| else 0
  have he : displaced g k ρ t = fun w => f (first w) (last w) := by
    funext w
    by_cases h : Limit.inner w < ρ
    · rw [displaced,indicator_of_mem (show w ∈ {w | Limit.inner w < ρ} from h)]
      unfold f
      rw [if_pos (show min (least (first w)) (least (last w)) < ρ from h)]
      unfold Q
      rw [diff_shift,zero_add]
    · rw [displaced,indicator_of_not_mem (show w ∉ {w | Limit.inner w < ρ} from h)]
      exact (if_neg h).symm
  rw [he]
  refine (Mode.count_sym (o:=.reverse false d) ⟨hd,hd'⟩ (board X) f
    (fun a b c e h h' => by simp only [f,least_perm h,least_perm h',Q_perm h,Q_perm h'])).trans ?_
  rw [board_L]
  have hu (F : ℝ → ℝ) : rescale 1 F = F := by funext x; simp [rescale]
  apply congrArg ((Mode.reverse false d).count (board X))
  funext Y Z
  simp only [pairTail,weightAt,bottom,hu,f,sieve]

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ}

theorem allShifts (j k J : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (hu : 2*d ≤ edge j k/2) :
    ∃ (g : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt (approximant j) (g x) x) ∧ Continuous g ∧
      ∀ᶠ i in (u : Filter ℕ), ∀ t, |t| ≤ edge j k/8 →
        ((board (S i)).switched d).eval (displaced g k (gap j k J) t) ≤ C := by
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss = 2*d := rfl
  have hp : 2*span j k+3*edge j k ≤ 1-o.loss-edge j k := by
    unfold span
    linarith only [hl,edge_first j k,hu,edge_pos j k]
  have hq : 2*(1/2-Four.width k/2)+3*edge j k ≤ 1-o.loss-edge j k := by
    linarith only [hl,edge_last j k,hu,edge_pos j k]
  obtain ⟨g,B,hg,hc,hp'⟩ := translated j k
  obtain ⟨D,hD⟩ := approx_profile k
  let c := explicitCosts
  refine ⟨g,8*dy J*(pairBudget B c.cap (edge j k) + pairBudget D c.cap (edge j k)),hg,hc,?_⟩
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho
    (edge_pos j k) (edge_lt j k))] with i hi hs
  intro t ht
  rw [displacedCount hd hd']
  exact (hs hi).total c.hcap (hp' t ht) hD hp hq J

#print axioms displacedCount
#print axioms allShifts

end EHReflect.Resolution.Mirror
