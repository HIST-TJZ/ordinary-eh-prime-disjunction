import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! A single ultrafilter fixes all the tests at once. The iterated version
keeps the inner index free to depend on the outer index. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set CompactlySupported

variable {ι κ : Type*}

def nested (u : Ultrafilter ι) (v : Ultrafilter κ) : Ultrafilter (ι × κ) :=
  u.bind fun i => v.map (Prod.mk i)

theorem nested_eventually {u : Ultrafilter ι} {v : Ultrafilter κ} {P : ι × κ → Prop} :
    (∀ᶠ x in (nested u v : Filter (ι × κ)), P x) ↔
      ∀ᶠ i in (u : Filter ι), ∀ᶠ j in (v : Filter κ), P (i,j) := Iff.rfl

theorem nested_tendsto {u : Ultrafilter ι} {v : Ultrafilter κ}
    {f : ι × κ → ℝ} {g : ι → ℝ} {a : ℝ}
    (h : ∀ᶠ i in (u : Filter ι), Tendsto (fun j => f (i,j)) v (𝓝 (g i)))
    (hc : Tendsto g u (𝓝 a)) :
    Tendsto f (nested u v) (𝓝 a) := by
  intro s hs
  obtain ⟨t,ht,ho,ha⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ x in (nested u v : Filter (ι × κ)), f x ∈ s
  rw [nested_eventually]
  filter_upwards [h,hc (ho.mem_nhds ha)] with i hi hgi
  exact (hi.eventually (ho.eventually_mem hgi)).mono fun _ hj => ht hj

theorem bounded_real {u : Ultrafilter ι} {f : ι → ℝ}
    (h : ∃ C, ∀ᶠ i in (u : Filter ι), |f i| ≤ C) :
    Tendsto f u (𝓝 (limUnder (u : Filter ι) f)) := by
  obtain ⟨C,hC⟩ := h
  have hs : Icc (-C) C ∈ u.map f := hC.mono fun _ hi => abs_le.mp hi
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hs
  exact tendsto_nhds_limUnder ⟨x,hx⟩

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [MeasurableSpace X] [BorelSpace X]

def Vague (u : Ultrafilter ι) (J : ι → (X → ℝ) → ℝ) (μ : Measure X) : Prop :=
  ∀ f : C_c(X,ℝ), Tendsto (fun i => J i f) u (𝓝 (∫ x, f x ∂μ))

theorem vague_limit (u : Ultrafilter ι) (J : ι → (X → ℝ) → ℝ)
    (ha : ∀ i f g, J i (f+g) = J i f + J i g)
    (hs : ∀ i (c : ℝ) f, J i (c • f) = c * J i f)
    (hp : ∀ᶠ i in (u : Filter ι), ∀ f, 0 ≤ f → 0 ≤ J i f)
    (hb : ∀ f : C_c(X,ℝ), ∃ C, ∀ᶠ i in (u : Filter ι), |J i f| ≤ C) :
    ∃ μ : Measure X, μ.Regular ∧ Vague u J μ := by
  let g := fun f : C_c(X,ℝ) => limUnder (u : Filter ι) (fun i => J i f)
  have hg (f : C_c(X,ℝ)) : Tendsto (fun i => J i f) u (𝓝 (g f)) := bounded_real (hb f)
  let Λ : C_c(X,ℝ) →ₗ[ℝ] ℝ :=
    { toFun := g
      map_add' := by
        intro f k
        exact tendsto_nhds_unique (hg (f+k)) (((hg f).add (hg k)).congr
          (fun i => (ha i f k).symm))
      map_smul' := by
        intro c f
        exact tendsto_nhds_unique (hg (c • f)) (((hg f).const_mul c).congr
          (fun i => (hs i c f).symm)) }
  have hΛ : ∀ f, 0 ≤ f → 0 ≤ Λ f := by
    intro f hf
    exact ge_of_tendsto (hg f) (hp.mono fun _ hi => hi _ hf)
  refine ⟨RealRMK.rieszMeasure hΛ,?_,?_⟩
  · unfold RealRMK.rieszMeasure
    infer_instance
  intro f
  rw [RealRMK.integral_rieszMeasure hΛ f]
  exact hg f

#print axioms vague_limit
#print axioms nested_tendsto
end EHReflect.Limit
