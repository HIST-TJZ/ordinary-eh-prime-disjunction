import EHReflect.SharpHigh
import EHReflect.SizedRetain

/-! Separate the numerical projection constant from the larger constants for all other tests. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tilt Tower Path Mirror
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β} {cst : Rates}
    {α δ : ℝ} {r m j k J L : ℕ}

theorem retain (he : Evidence u cst δ T) (hm : 2 ≤ m)
    (hα : 0 < α) (hr : r ≤ maxRank α)
    (htop : ∀ s, UpperRanks u (T.switched m) (choice s) (choice (!s))
      (gap j k J/400) (2*Path.band m) Sharp.allowance) (hb : 2*Path.band m ≤ gap j k J/400)
    (hx : priceHigh Sharp.allowance (gap j k J) r ≤ 1/16)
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
  have h₃ := Sharp.high_estimate he false hm hρ hρ'.le (htop false) hb r
  have h₄ := Sharp.high_estimate he true hm hρ hρ'.le (htop true) hb r
  filter_upwards [hp,h₁,h₂,h₃,h₄,hsym,hz.eventually (lt_mem_nhds (by norm_num : (7:ℝ)/8 < 1))]
      with i hi h₁i h₂i h₃i h₄i hsymi hmi
  have hq := (mul_le_mul_of_nonneg_left (add_le_add h₁i h₂i)
    (maxMixed_pos α).le).trans_eq (loss_budget hα)
  have hε := (Mirror.remainder hr hi j k J).trans
    (add_le_add (add_le_add hsymi hq) (add_le_add (h₃i.trans hx) (h₄i.trans hx)))
  change 7/8 < (T.switched m i).eval (blend j k) at hmi
  linarith only [hε,hmi]


#print axioms retain
end EHReflect.Resolution.Sharp
