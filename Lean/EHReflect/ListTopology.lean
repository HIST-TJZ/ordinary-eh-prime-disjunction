import EHReflect.ListBorel
import Mathlib.Topology.List
import Mathlib.Topology.Metrizable.Urysohn

/-! Use the usual topology on finite lists, with length discrete. -/
noncomputable section
namespace EHReflect
open Set Filter Topology TopologicalSpace MeasureTheory

@[fun_prop] theorem parts_length : Continuous (List.length : Parts → ℕ) :=
  continuous_iff_continuousAt.mpr List.continuousAt_length

@[fun_prop] theorem parts_coord (i : ℕ) : Continuous (fun l : Parts => l.getD i 0) := by
  apply continuous_iff_continuousAt.mpr
  intro l
  induction l generalizing i with
  | nil =>
    rw [ContinuousAt,nhds_nil]
    exact tendsto_pure_nhds _ _
  | cons a l ih =>
    rw [ContinuousAt,List.tendsto_cons_iff]
    cases i with
    | zero => simp only [List.getD_cons_zero]; exact tendsto_fst
    | succ i =>
      simp only [List.getD_cons_succ]
      exact (ih i).tendsto.comp tendsto_snd

theorem continuous_encode : Continuous encodeParts :=
  parts_length.prodMk (continuous_pi parts_coord)

def decodeParts (p : ℕ × (ℕ → ℝ)) := (List.range p.1).map p.2

theorem continuous_list_map {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    (l : List α) : Continuous (fun f : α → β => l.map f) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact List.continuous_cons.comp ((continuous_apply a).prodMk ih)

theorem continuous_decode : Continuous decodeParts :=
  continuous_prod_of_discrete_left.mpr fun n => continuous_list_map (List.range n)

theorem embed_parts : IsEmbedding encodeParts :=
  (show Function.LeftInverse decodeParts encodeParts from chart_length).isEmbedding
    continuous_decode continuous_encode

instance partsT2 : T2Space (List ℝ) := embed_parts.t2Space
instance partsSecond : SecondCountableTopology (List ℝ) := embed_parts.secondCountableTopology
instance partsSpace : BorelSpace (List ℝ) where
  measurable_eq := by
    change MeasurableSpace.comap encodeParts _ = _
    have e : (inferInstance : MeasurableSpace (ℕ × (ℕ → ℝ))) = borel _ := BorelSpace.measurable_eq
    rw [e,← borel_comap,← embed_parts.eq_induced]

instance partsLocal : WeaklyLocallyCompactSpace (List ℝ) where
  exists_compact_mem_nhds l := by
    induction l with
    | nil =>
      refine ⟨{[]},isCompact_singleton,?_⟩
      simp
    | cons a l ih =>
      obtain ⟨s,hs,hn⟩ := ih
      obtain ⟨t,ht,hm⟩ := exists_compact_mem_nhds a
      refine ⟨_,(ht.prod hs).image List.continuous_cons,?_⟩
      have e : 𝓝 (a::l) = Filter.map (fun p : ℝ × Parts => p.1 :: p.2) (𝓝 a ×ˢ 𝓝 l) := by
        rw [nhds_cons,Filter.map_prod]
        rfl
      rw [e]
      exact image_mem_map (prod_mem_prod hm hn)

example : LocallyCompactSpace Parts := inferInstance
example : MetrizableSpace Parts := inferInstance

#print axioms partsSpace
#print axioms partsLocal
end EHReflect
