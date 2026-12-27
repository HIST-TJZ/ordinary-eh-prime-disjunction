import EHReflect.BetaBlock
import EHReflect.BetaGeom

/-! The entire centered residual is covered with no repeated sum over smaller central scales. -/
noncomputable section
namespace EHReflect.Resolution.Beta
open Filter Topology MeasureTheory Limit Arithmetic Four Finset Set Tower Tilt
open scoped ContDiff

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v : Ω → Parts} {k n : ℕ}

theorem bands (hk : k=4*n)
    (hu : Measurable u) (hv : Measurable v) (h : Projection μ u v cap)
    (hs : ∀ᵐ w ∂μ, (v w).sum = 1)
    (hi : Integrable (fun w => Q (bump k) (u w) * Four.single (v w)) μ) :
    (∫ w, ‖Q (bump k) (u w) * Four.single (v w)‖ ∂μ) ≤ due k := by
  let E := fun i : ℕ => blocks u v (i,0)
  let f := fun w => ‖Q (bump k) (u w) * Four.single (v w)‖
  have hE : ∀ i, MeasurableSet (E i) := fun i => blocks_meas hu hv _
  have hdis : Pairwise fun i j => Disjoint (E i) (E j) :=
    fun _ _ hn => blocks_disjoint u v fun h => hn (congrArg Prod.fst h)
  have hid : IntegrableOn f (⋃ i, E i) μ := hi.norm.integrableOn
  have he := hasSum_integral_iUnion hE hdis hid
  have heq : (∫ w in ⋃ i, E i, f w ∂μ) = ∫ w, f w ∂μ := by
    rw [← integral_indicator (MeasurableSet.iUnion hE)]
    apply integral_congr_ae
    filter_upwards [hs] with w hw
    by_cases hz : Four.single (v w) = 0
    · by_cases hm : w ∈ ⋃ i, E i <;> simp [hm,f,hz]
    obtain ⟨i,hi⟩ := patch_cover (u w)
    have hx : w ∈ ⋃ i, E i := mem_iUnion.mpr ⟨i,hi,Fifth.singleton_zero hw hz⟩
    exact indicator_of_mem hx f
  obtain ⟨c,hc,hc'⟩ := chargeSum k
  have hp : ∀ i, (∫ w in E i, f w ∂μ) ≤ charge k i := block h hk hi
  rw [heq] at he
  exact (hasSum_le hp he hc).trans hc'

#print axioms bands

end EHReflect.Resolution.Beta
