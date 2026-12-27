import EHReflect.LocalTotal

/-! Choose the orientation after covering the residual integers, with a fixed positive balance parameter. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

open Short SizedLimit

open Path

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ} {c : ℝ}

theorem room (n : ℕ) : ∀ᶠ X : ℕ in atTop, 2 ≤ Four.width n*Real.log X := by
  filter_upwards [log_top.eventually (eventually_ge_atTop (2/Four.width n))] with X hx
  exact (div_le_iff₀' (Four.width_pos n)).mp hx

theorem pairEstimate (j k : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {m : ℕ} (hm : Step m) (hu : 2*band m ≤ edge j k) {J : ℕ} (hJ : 0 < J) (hc' : 0 < c) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched (band m)).eval (absPair j k J)
      ≤ 8*Four.dy J*cost (edge j k) c := by
  let o := Mode.reverse false (band m)
  have hd := band_pos hm.1
  have hd' := band_limit hm.1
  have ho : o.Allowed := ⟨hd,hd'⟩
  have hl : o.loss = 2*band m := rfl
  have hp : 2*(1/2-Four.width j/2)+3*edge j k ≤ 1-o.loss-edge j k := by
    linarith only [hl,edge_first j k,hu]
  have hq : 2*(1/2-Four.width k/2)+3*edge j k ≤ 1-o.loss-edge j k := by
    linarith only [hl,edge_last j k,hu]
  filter_upwards [hX,hS.eventually (PairRoom.eventual_at_level he ho
    (edge_pos j k) (edge_lt j k)), hS.eventually Sharp.guardEventually,
    hS.eventually (Sharp.prepared he j (edge_first j k)), hS.eventually (Sharp.prepared he k (edge_last j k)), hS.eventually (room j),
    hS.eventually (room k)] with i hi hs hc hf hg hl₁ hl₂
  unfold absPair
  rw [tail_exact hd hd']
  exact total hc' (hs hi) hc (edge_first j k) (edge_last j k) hf.some hg.some hl₁ hl₂ hp hq hJ


#print axioms room
#print axioms pairEstimate

end EHReflect.Resolution.Localize
