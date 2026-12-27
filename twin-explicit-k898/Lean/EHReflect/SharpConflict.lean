import EHReflect.FifthCompact
import EHReflect.SharpRetain
import EHReflect.SharpFifth

/-! Separate the numerical projection constant from the larger constants for all other tests. -/
noncomputable section
namespace EHReflect.Resolution.Sharp
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set
open scoped ContDiff

open Four Tilt Tower Path Mirror Fifth
variable {β : Type*} {u : Ultrafilter ℕ} {T : Tables β}
    {α δ : ℝ} {r m j k J L : ℕ}

theorem conflict (hρ : Down 2 (gap j k J) (-L)) (he : Evidence u numericRates δ T)
    (hm : 2 ≤ m) (hα : 0 < α) (hr' : r ≤ maxRank α)
    (htop : ∀ s, UpperRanks u (T.switched m) (choice s) (choice (!s))
      (gap j k J/400) (2*Path.band m) Sharp.allowance) (hb : 2*Path.band m ≤ gap j k J/400)
    (hr : 9*L+31 ≤ r) (ha : OnlyLow u T m (gap j k J) α r)
    (hz : Tendsto (fun i => (T.switched m i).eval (blend j k)) u (𝓝 1))
    (hsym : ∀ᶠ i in (u : Filter ℕ), (T.switched m i).eval (Mirror.small j k J) ≤ 3/16)
    (hcharge : due (2^31) k ≤ 1/8)
    (hop : ∀ s, OpenRows u (fun i => trim (gap j k J) (T.switched m i))
      (choice s) (choice (!s)) (200*allowance)) : False := by
  obtain ⟨hp,hp'⟩ := gap_range j k J
  have hx := Sharp.highNumeric hρ hr
  have ht := Sharp.retain he hm hα hr' htop hb hx ha hz hsym
  have hf := he.rear false m (at_step hm)
  have hq := Fifth.upper hp hp'
    (Eventually.of_forall fun i => trim_retains _ (T.switched m i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair m (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true m (at_step hm)).unit)
    (hop false) (hop true)
    Sharp.concrete Sharp.gain_cost (mul_nonneg (by norm_num) allowNN)
    j k ht
  linarith only [hq,hcharge]

#print axioms conflict

end EHReflect.Resolution.Sharp
