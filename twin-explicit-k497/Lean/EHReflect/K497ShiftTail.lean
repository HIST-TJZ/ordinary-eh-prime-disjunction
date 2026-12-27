import EHReflect.K497ShiftProfile
import EHReflect.MirrorMain

/-! One short-tail budget shared by every sufficiently small translate of the same derivative. -/
noncomputable section
namespace EHReflect.Resolution.K497
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short

def displaced (g : ℝ → ℝ) (ρ t : ℝ) : Pair → ℝ :=
  {w | Limit.inner w < ρ}.indicator fun w => |diff (first w) g t * Q (broad) (last w)|

theorem displacedContinuous {g : ℝ → ℝ} (h : Continuous g) (ρ : ℝ) (w : Pair) :
    Continuous (fun t => displaced g ρ t w) := by
  unfold displaced
  by_cases hw : Limit.inner w < ρ
  · simp only [indicator_of_mem (show w ∈ {w | Limit.inner w < ρ} from hw)]
    exact ((diff_cont (l:=fun _ : ℝ => first w) continuous_const h continuous_id).mul continuous_const).abs
  · simp only [indicator_of_not_mem (show w ∉ {w | Limit.inner w < ρ} from hw)]
    exact continuous_const

theorem displacedCount {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (X : ℕ)
    (g : ℝ → ℝ) (ρ t : ℝ) :
    ((board X).switched d).eval (displaced g ρ t) =
      (Mode.reverse false d).count (board X) (pairTail X ρ (fun x => g (x+t)) (broad)) := by
  let f := fun x z : Parts => if min (least x) (least z) < ρ then
      |Q (fun a => g (a+t)) x * Q (broad) z| else 0
  have he : displaced g ρ t = fun w => f (first w) (last w) := by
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

theorem allShiftsWide (he : EHAt (stride (edge)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1/12) (hu : 2*d ≤ edge/2) :
    ∃ (g : ℝ → ℝ) (C : ℝ), (∀ x, HasDerivAt (narrow) (g x) x) ∧ Continuous g ∧
      ∀ᶠ i in (u : Filter ℕ), ∀ t, |t| ≤ edge/8 →
        ((board (S i)).switched d).eval (displaced g (gap) t) ≤ C := by
  let o := Mode.reverse false d
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss = 2*d := rfl
  have hp : 2*span+3*edge ≤ 1-o.loss-edge := by
    norm_num [span,edge] at hu ⊢
    rw [hl]
    linarith
  have hq : 2*(1/4:ℝ)+3*edge ≤ 1-o.loss-edge := by
    norm_num [edge] at hu ⊢
    rw [hl]
    linarith
  obtain ⟨g,B,hg,hc,hp'⟩ := translatedWide
  obtain ⟨D,hD⟩ := broadProfile
  let c := explicitCosts
  refine ⟨g,8*dy 14*(pairBudget B c.cap (edge) + pairBudget D c.cap (edge)),hg,hc,?_⟩
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho
    edge_pos (by norm_num [edge]))] with i hi hs
  intro t ht
  rw [displacedCount hd hd']
  exact (hs hi).total c.hcap (hp' t ht) hD hp hq 14

#print axioms displacedCount
#print axioms allShiftsWide

end EHReflect.Resolution.K497
