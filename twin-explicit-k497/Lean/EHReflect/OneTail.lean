import EHReflect.OneCosts
import EHReflect.OneRank

/-! At fixed positive slack the exceptional short factors in both
tails have explicit bounds independent of the resolution and sequence. -/
noncomputable section
namespace EHReflect.Resolution
open Short Limit Filter Topology Arithmetic Path

variable {u : Ultrafilter ℕ} {S : ℕ → ℕ} (c : Costs)

theorem third_charge (he : EHAt (stride (1/64))) (hS : Tendsto S u atTop)
    (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i)) (s : Bool) {m : ℕ} (hm : Step m)
    {ρ : ℝ} (hp : 0 < ρ) (h₁ : ρ ≤ 1/64) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).front s).eval
      ((tiny ρ).indicator (third (width m))) ≤ 6*(ρ/width m)^2*c.rates.thirdCost m := by
  have ho : (Mode.direct s).Allowed := trivial
  have hb := width_pos hm.1
  have hu : ρ < 1 := by linarith
  have hr := (Test.totalRapid_at_level he 2).to_zero.const_mul (c.base^2)
  rw [mul_zero] at hr
  filter_upwards [hX,hS.eventually (ho.stage (by norm_num : (0:ℝ)<1/64)),
    hS.eventually (sized_eventual hb (width_one hm.1)),
    hS.eventually (sized_eventual (by norm_num : (0:ℝ)<1/64) (by norm_num)),
    hS.eventually (hr.eventually (gt_mem_nhds zero_lt_one)),
    hS.eventually (log_gap_zero.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4)))]
    with i hi hs hz hv hw hx
  have hm' : thirdMajor (S i) s (width m) ρ ≤ c.rates.thirdCost m :=
    (third_major c.hcap (c.hbase _ hb) hm.small hp h₁ (hs hi) hz hv).trans (add_le_add_left hw.le _)
  exact (third_dominated s hb hp hu hx).trans (mul_le_mul_of_nonneg_left hm' (by positivity))

theorem pair_charge (j k : ℕ) (he : EHAt (stride (edge j k)))
    (hS : Tendsto S u atTop) (hX : ∀ᶠ i in (u : Filter ℕ), GoodBase (S i))
    {m : ℕ} (hm : Step m) (hu : 2*band m ≤ edge j k) (J : ℕ) :
    ∀ᶠ i in (u : Filter ℕ), ((board (S i)).switched (band m)).eval (absPair j k J)
      ≤ 8*Four.dy J*c.rates.pairCost j k := by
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
    (edge_pos j k) (edge_lt j k))] with i hi hs
  unfold absPair
  rw [tail_exact hd hd']
  exact (hs hi).total c.hcap (c.hhalf j) (c.hhalf k) hp hq J

#print axioms third_charge
#print axioms pair_charge
end EHReflect.Resolution
