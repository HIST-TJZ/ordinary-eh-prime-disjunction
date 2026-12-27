import EHReflect.WeightRetain

/-! The retained estimate contradicts absence of a simultaneous singleton using the same fifth-power tail. -/
noncomputable section
namespace EHReflect.Resolution.Weighted
open Filter Topology MeasureTheory Limit Arithmetic Short Finset Set Path Tower Tilt Moments
open scoped ContDiff

open Four Mirror Fifth

variable {m p t u w G q L r a l j k J : ℕ} {β : Type*} {v : Ultrafilter ℕ}
    {T : Tables β} {F : ℝ → ℝ} {ρ : ℝ}

theorem Parameters.conflict (h : Parameters m p t u w G q L r a l)
    (f : Sharp.Plan j k J L)
    (he : Evidence v numericRates (rad (posIndex p)) T)
    (ho : Opposite.Other v T numericRates (sieve u))
    (htop : ∀ s, UpperRanks v (T.switched (2^m)) (choice s) (choice (!s))
      (gap j k J/400) (2*Path.band (2^m)) Sharp.allowance)
    (hz : Tendsto (fun i => (T.switched (2^m) i).eval (blend j k)) v (𝓝 1))
    (hsym : ∀ᶠ i in (v : Filter ℕ), (T.switched (2^m) i).eval (Mirror.small j k J) ≤ 3/16)
    (hop : ∀ s, OpenRows v (fun i => trim (gap j k J) (T.switched (2^m) i))
      (choice s) (choice (!s)) (200*Sharp.allowance)) : False := by
  have hm := pairGe h.budget.bulk
  have hρ := downGap f.order f.space
  obtain ⟨hp,hp'⟩ := gap_range j k J
  have ht := h.retain he ho hρ htop hz hsym
  have hf := he.rear false _ (at_step hm)
  have hq := Fifth.upper hp hp'
    (Eventually.of_forall fun i => trim_retains _ (T.switched (2^m) i))
    (hf.pos.mono fun _ hi => trim_pos _ hi)
    ((he.noPair _ (at_step hm)).mono fun _ hi => trim_holds _ hi)
    (trim_unit _ hf.unit) (trim_unit _ (he.rear true _ (at_step hm)).unit)
    (hop false) (hop true)
    Sharp.concrete Sharp.gain_cost (mul_nonneg (by norm_num) Sharp.allowNN)
    j k ht
  linarith only [hq,f.second]

#print axioms Parameters.conflict
end EHReflect.Resolution.Weighted
