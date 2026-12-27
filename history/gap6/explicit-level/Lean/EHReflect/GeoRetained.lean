import EHReflect.GeoBasic

/-! The retained lower bound uses only the cap and the low-rank mass estimate. No product comparison with the true roughness remains. -/
noncomputable section
namespace EHReflect.Resolution.Geo
open Filter Topology MeasureTheory Limit Arithmetic Path Finset Set Tower Tilt Moments Opposite

open Four
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {α δ : ℝ} {r m j k J L : ℕ}

theorem retained (he : Evidence u cst δ T) (hm : 2 ≤ m)
    (hα : 0 < α) (hr : r ≤ maxRank α)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (ht : 8*dy J*cst.pairCost j k ≤ 1/8)
    (hx : priceHigh cst.A (gap j k J) r ≤ 1/16)
    (ha : OnlyLow u T m (gap j k J) α r) :
    ∀ᶠ i in (u : Filter ℕ),
      3/8 ≤ (trim (gap j k J) (T.switched m i)).eval (mixed j k) := by
  obtain ⟨hρ,hρ'⟩ := gap_range j k J
  have hs := at_step hm
  have hp := (he.rear false m hs).pos
  have hf : unitRows u (T.switched m) first := (he.rear false m hs).unit
  have hl : unitRows u (T.switched m) last := (he.rear true m hs).unit
  have h₁ := lowCost hρ hα hr hp hf (ha false)
  have h₂ := lowCost hρ hα hr hp hl (ha true)
  have h₃ := high_estimate he false hm hρ hρ'.le hd hb r
  have h₄ := high_estimate he true hm hρ hρ'.le hd hb r
  have hl' : gap j k J/400 ≤ edge j k := by linarith only [hρ,gap_le j k J]
  have hd' := hd.trans hl'
  have hb' := hb.trans hl'
  filter_upwards [hp,h₁,h₂,h₃,h₄,he.smallPair j k hd' m hs hb' J,
    (he.main j k hd' m hs hb').eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsi hmi
  have hq := (mul_le_mul_of_nonneg_left (add_le_add h₁i h₂i)
    (maxMixed_pos α).le).trans_eq (loss_budget hα)
  have hε := (remainder hr hi j k J).trans
    (add_le_add (add_le_add (hsi.trans ht) hq) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched m i).eval (mixed j k) at hmi
  linarith only [hε,hmi]
theorem obstruction (f : Front j k J L) (he : Evidence u numericRates δ T)
    (hm : 2 ≤ m) (hα : 0 < α) (hr' : r ≤ maxRank α)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (hr : 9*L+6100 ≤ r) (ha : OnlyLow u T m (gap j k J) α r) : False := by
  obtain ⟨hp,hp'⟩ := gap_range j k J
  have hρ := downGap f.order f.space
  have hx := highNumeric hρ hr
  have ht := retained he hm hα hr' hd hb (tailPaid f.order f.boundary) hx ha
  have hf := he.rear false m (at_step hm)
  have hq := retained_bound hp hp'
    (Eventually.of_forall fun i => trim_retains _ (T.switched m i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair m (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true m (at_step hm)).unit)
    (retained_columns he (at_step hm) hp'.le hd hb false)
    (retained_columns he (at_step hm) hp'.le hd hb true)
    gain_numeric (mul_nonneg (by norm_num) numericRates.nn)
    j k (priced_fourth (profile_numeric k)) ht
  linarith only [hq,f.payFirst,f.paySecond]

#print axioms retained
#print axioms obstruction

end EHReflect.Resolution.Geo
