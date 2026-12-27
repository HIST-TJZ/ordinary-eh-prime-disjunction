import EHReflect.LocalPlan

/-! The retained estimate contradicts absence of a simultaneous singleton by the fractional square bound. -/
noncomputable section
namespace EHReflect.Resolution.Localize
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff
open Lattice

open Separate Weighted Four Mirror

variable {p m z I G q L r a b j k J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem conflict (h : Mesh m z I G q L r a b j)
    (f : Plan j k J L)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Coupling.Together v T m z G q a)
    (htop : ∀ s, UpperRanks v (T.switched (2^z)) (choice s) (choice (!s))
      (gap j k J/400) (2*Path.band (2^z)) Sharp.allowance)
    (hz : Tendsto (fun i => (T.switched (2^z) i).eval (blend j k)) v (𝓝 1))
    (hsym : ∀ᶠ i in (v : Filter ℕ), (T.switched (2^z) i).eval (Mirror.small j k J) ≤ 3/16)
    (hop : ∀ s, OpenRows v (fun i => trim (gap j k J) (T.switched (2^z) i))
      (choice s) (choice (!s)) (200*Sharp.allowance)) : False := by
  have hm := pairGe h.window
  have hρ := downGap f.order f.space
  obtain ⟨hp,hp'⟩ := gap_range j k J
  have ht := retain h he ho f.order hρ htop hz hsym
  have hf := he.rear false _ (at_step hm)
  obtain ⟨n,hn⟩ := f.multiple
  have hq := Beta.upper hp hp'
    (Eventually.of_forall fun i => trim_retains _ (T.switched (2^z) i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair _ (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true _ (at_step hm)).unit)
    (hop false) (hop true)
    j hn ht
  linarith only [hq,f.second]

#print axioms conflict
end EHReflect.Resolution.Localize
