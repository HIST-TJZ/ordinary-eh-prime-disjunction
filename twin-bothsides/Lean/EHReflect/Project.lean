import EHReflect.OpenRows

/-! Explicit transfer from open one-column bounds to dyadic
projection budgets. Neither edge of the smaller band needs an atom lemma. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set Four

variable {ι β : Type*} {u : Ultrafilter ι} {R : ι → Row β Pair}
    {a c : Pair → Parts} {P : ℝ} {μ : Measure Pair}

theorem strip_gt {n : ℕ} {l : Parts} (h : l ∈ strip n) : low n < least l := by
  have h₁ : low n < 1 := by unfold low; linarith [dy_le n]
  exact (least_gt h₁).mpr fun x hx => lt_of_not_ge fun hn => h.2 ⟨x,hx,hn⟩

theorem OpenRows.projection [μ.Regular] (hr : OpenRows u R a c P)
    (hp : ∀ᶠ i in (u : Filter ι), (R i).Pos)
    (hv : Vague u (fun i => (R i).eval) μ) (ha : Continuous a) (hc : Continuous c)
    (hP : 0 ≤ P)
    (hs : ∀ᵐ w ∂μ, (posList (a w) ∧ (a w).sum = 1) ∧ (posList (c w) ∧ (c w).sum = 1)) :
    Projection μ a c P := by
  intro p f hf hn
  obtain ⟨m,he⟩ := hr.map hp hv ha hc hP p
  let A := blocks a c p
  let D := region a c p
  let F := (strip p.1).indicator f
  have hF : ∀ k, STest k F := fun k => (hf k).indicator (strip_meas _)
  have hF₀ : ∀ l, 0 ≤ F l := indicator_nonneg (fun l _ => hn l)
  have hA : MeasurableSet A := blocks_meas ha.measurable hc.measurable p
  have hsub : A ≤ᵐ[μ] D := by
    filter_upwards [hs] with w hw
    intro h
    exact ⟨strip_gt ((patch_real hw.1.1 hw.1.2).mp h.1),
      strip_gt ((patch_real hw.2.1 hw.2.2).mp h.2)⟩
  have heq : F ∘ a =ᵐ[μ.restrict A] fun w => f (a w) := by
    filter_upwards [ae_restrict_of_ae hs,ae_restrict_mem hA] with w hw h
    exact indicator_of_mem ((patch_real hw.1.1 hw.1.2).mp h.1) _
  have h₀ := div_nonneg hP (dy_pos p.2).le
  have h₁ := half_pos (low_pos p.1)
  have hi := ref_integrable h₀ h₁ m hF
  have hi' : Integrable (F ∘ a) (μ.restrict D) := (hi.mono_measure he).comp_measurable ha.measurable
  have hm := Measure.restrict_mono_ae hsub
  refine ⟨m,((hi'.mono_measure hm).congr heq),?_⟩
  rw [← integral_congr_ae heq]
  apply le_trans (integral_mono_measure hm (Eventually.of_forall fun w => hF₀ (a w)) hi')
  rw [← integral_map ha.measurable.aemeasurable (hF 0).meas.aestronglyMeasurable]
  exact (integral_mono_measure he (Eventually.of_forall hF₀) hi).trans
    (ref_strip h₀ h₁ (half_le_self (low_pos _).le) m hf).le

#print axioms OpenRows.projection
end EHReflect.Limit
