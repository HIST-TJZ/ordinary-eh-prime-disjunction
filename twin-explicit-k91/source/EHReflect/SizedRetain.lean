import EHReflect.SizedGuard

/-! Separate the numerical projection constant from the larger constants for all other tests. -/
noncomputable section
namespace EHReflect.Resolution.SizedLimit
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tilt Tower Path Mirror
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {α δ : ℝ} {r m j k J L : ℕ}

theorem retain (he : Evidence u cst δ T) (hm : 2 ≤ m)
    (hα : 0 < α) (hr : r ≤ maxRank α)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (hx : priceHigh cst.A (gap j k J) r ≤ 1/16)
    (ha : OnlyLow u T m (gap j k J) α r)
    (hz : Tendsto (fun i => (T.switched m i).eval (blend j k)) u (𝓝 1))
    (hsym : ∀ᶠ i in (u : Filter ℕ), (T.switched m i).eval (Mirror.small j k J) ≤ 3/16) :
    ∀ᶠ i in (u : Filter ℕ),
      5/16 ≤ (trim (gap j k J) (T.switched m i)).eval (blend j k) := by
  obtain ⟨hρ,hρ'⟩ := gap_range j k J
  have hs := at_step hm
  have hp := (he.rear false m hs).pos
  have hf : unitRows u (T.switched m) first := (he.rear false m hs).unit
  have hl : unitRows u (T.switched m) last := (he.rear true m hs).unit
  have h₁ := lowCost hρ hα hr hp hf (ha false)
  have h₂ := lowCost hρ hα hr hp hl (ha true)
  have h₃ := high_estimate he false hm hρ hρ'.le hd hb r
  have h₄ := high_estimate he true hm hρ hρ'.le hd hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hq := (mul_le_mul_of_nonneg_left (add_le_add h₁i h₂i)
    (maxMixed_pos α).le).trans_eq (loss_budget hα)
  have hε := (Mirror.remainder hr hi j k J).trans
    (add_le_add (add_le_add hsymi hq) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched m i).eval (blend j k) at hmi
  linarith only [hε,hmi]

theorem conflict (hρ : Down 2 (gap j k J) (-L)) (he : Evidence u numericRates δ T)
    (hm : 2 ≤ m) (hα : 0 < α) (hr' : r ≤ maxRank α)
    (hd : δ ≤ gap j k J/400) (hb : 2*Path.band m ≤ gap j k J/400)
    (hr : 9*L+6100 ≤ r) (ha : OnlyLow u T m (gap j k J) α r)
    (hz : Tendsto (fun i => (T.switched m i).eval (blend j k)) u (𝓝 1))
    (hsym : ∀ᶠ i in (u : Filter ℕ), (T.switched m i).eval (Mirror.small j k J) ≤ 3/16)
    (hcharge : Four.charge (200*allowance) gainPrice 1 k ≤ 1/8)
    (hop : ∀ s, OpenRows u (fun i => trim (gap j k J) (T.switched m i))
      (choice s) (choice (!s)) (200*allowance)) : False := by
  obtain ⟨hp,hp'⟩ := gap_range j k J
  have hx := highNumeric hρ hr
  have ht := retain he hm hα hr' hd hb hx ha hz hsym
  have hf := he.rear false m (at_step hm)
  have hq := retainedBound hp hp'
    (Eventually.of_forall fun i => trim_retains _ (T.switched m i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair m (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true m (at_step hm)).unit)
    (hop false) (hop true)
    gain_numeric (mul_nonneg (by norm_num) allowNN)
    j k ht
  linarith only [hq,hcharge]

#print axioms retain
#print axioms conflict

end EHReflect.Resolution.SizedLimit
