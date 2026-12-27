import EHReflect.SizedTotal

/-! Uniform dyadic comparison on the actual reflected rows using the original ordinary level. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Path
variable {u : Ultrafilter ℕ} {S : ℕ → ℕ} {ρ : ℝ}

def tailCost (j k : ℕ) :=
  unitCost (secondPrice j) ceiling (edge j k) + unitCost (secondPrice k) ceiling (edge j k)

theorem readyProfile (he : EHAt (stride ρ)) (j : ℕ) :
    ∀ᶠ X in atTop, Nonempty (Small X ρ (approxPrice j) (secondPrice j) (Four.approximant j)) := by
  obtain ⟨K,hK⟩ := Four.approximant_cost j 7
  have hr := (Test.totalRapid_at_level he 0).to_zero.const_mul ((approxPrice j)^2)
  rw [mul_zero] at hr
  filter_upwards [pre_log_top.eventually (eventually_ge_atTop (132*K)),
    hr.eventually (gt_mem_nhds zero_lt_one)] with X hx hv
  exact ⟨⟨K,hK,approxTwo j,hx,hv.le⟩⟩

theorem pairEstimate (j k : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {m : ℕ} (hm : Step m) (hu : 2*band m ≤ edge j k) (J : ℕ) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched (band m)).eval (absPair j k J)
      ≤ 8*Four.dy J*tailCost j k := by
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
    (edge_pos j k) (edge_lt j k)), hS.eventually guardEventually,
    hS.eventually (readyProfile he j), hS.eventually (readyProfile he k)] with i hi hs hc hf hg
  unfold absPair
  rw [tail_exact hd hd']
  exact total (hs hi) hc (approx_explicit j) (approx_explicit k) hf.some hg.some hp hq J

#print axioms readyProfile
#print axioms pairEstimate

end EHReflect.Resolution.SizedLimit
