import EHReflect.Differences
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.GiryMonad

/-! Borel space of real words with arbitrary finite length. A word is
encoded by its length and its zero-padded coordinates. -/
noncomputable section
namespace EHReflect
open MeasureTheory Set
abbrev Parts := List ℝ

def encodeParts (l : Parts) : ℕ × (ℕ → ℝ) := (l.length, fun i => l.getD i 0)
instance partsBorel : MeasurableSpace (List ℝ) := MeasurableSpace.comap encodeParts inferInstance

theorem measurable_encode : Measurable encodeParts := measurable_iff_comap_le.mpr le_rfl

@[fun_prop] theorem length_meas : Measurable (List.length : Parts → ℕ) := measurable_encode.fst
@[fun_prop] theorem coord_meas (i : ℕ) : Measurable (fun l : Parts => l.getD i 0) :=
  (measurable_pi_apply i).comp measurable_encode.snd

theorem parts_meas {α : Type*} [MeasurableSpace α] {f : α → Parts}
    (h₁ : Measurable (fun x => (f x).length))
    (h₂ : ∀ i, Measurable (fun x => (f x).getD i 0)) : Measurable f := by
  have h : Measurable (encodeParts ∘ f) := h₁.prodMk (measurable_pi_iff.mpr h₂)
  rw [measurable_iff_comap_le] at h ⊢
  rwa [partsBorel,MeasurableSpace.comap_comp]

@[fun_prop] theorem mcons {α : Type*} [MeasurableSpace α] {f : α → ℝ} {l : α → Parts}
    (hf : Measurable f) (hl : Measurable l) :
    Measurable (fun x => f x :: l x) := by
  apply parts_meas
  · simp only [List.length_cons]
    exact (length_meas.comp hl).add_const 1
  rintro (_|i)
  · simp only [List.getD_cons_zero]; exact hf
  · simp only [List.getD_cons_succ]; exact (coord_meas i).comp hl

theorem chart_length (l : Parts) :
    (List.range l.length).map (fun i => l.getD i 0) = l := by
  apply List.ext_getElem (by simp)
  intro i hi hi'
  rw [List.getElem_map,List.getElem_range,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  rfl

theorem parts_by_length {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {l : α → Parts} (hl : Measurable l) (f : α → Parts → β)
    (hf : ∀ a : List (α → ℝ), (∀ g ∈ a, Measurable g) →
      Measurable (fun x => f x (a.map (fun g => g x)))) :
    Measurable (fun x => f x (l x)) := by
  let h := fun (n : ℕ) (x : α) => f x ((List.range n).map (fun i => (l x).getD i 0))
  have hm (n : ℕ) : Measurable (h n) := by
    have h' := hf ((List.range n).map (fun i x => (l x).getD i 0)) (by
      intro g hg
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
      exact (coord_meas i).comp hl)
    simpa only [List.map_map,Function.comp_def,h] using h'
  intro s hs
  have he : (fun x => f x (l x)) ⁻¹' s =
      ⋃ n : ℕ, ((List.length ∘ l) ⁻¹' {n}) ∩ (h n ⁻¹' s) := by
    ext x
    simp only [mem_preimage,mem_iUnion,mem_inter_iff,Function.comp_apply,mem_singleton_iff]
    simp only [exists_eq_left', h, chart_length]
  rw [he]
  exact MeasurableSet.iUnion fun n => ((length_meas.comp hl) (measurableSet_singleton n)).inter
    (hm n hs)

theorem parts_by_chart {β : Type*} [MeasurableSpace β] {f : Parts → β}
    (hf : ∀ a : List (Parts → ℝ), (∀ g ∈ a, Measurable g) →
      Measurable (fun x => f (a.map (fun g => g x)))) : Measurable f :=
  parts_by_length measurable_id (fun _ => f) hf

@[fun_prop] theorem sum_meas : Measurable (List.sum : Parts → ℝ) := by
  apply parts_by_chart
  intro a ha
  exact List.measurable_sum a ha

@[fun_prop] theorem prod_meas : Measurable (List.prod : Parts → ℝ) := by
  apply parts_by_chart
  intro a ha
  exact List.measurable_prod a ha

@[fun_prop] theorem mappend {α : Type*} [MeasurableSpace α] {l k : α → Parts}
    (hl : Measurable l) (hk : Measurable k) :
    Measurable (fun x => l x ++ k x) := by
  apply parts_by_length hl (fun x a => a ++ k x)
  intro a ha
  induction a with
  | nil => exact hk
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    exact mcons ha.1 (ih ha.2)

@[fun_prop] theorem mdiff {α : Type*} [MeasurableSpace α]
    {l : α → Parts} {x : α → ℝ} {F : ℝ → ℝ}
    (hl : Measurable l) (hF : Measurable F) (hx : Measurable x) :
    Measurable (fun i => diff (l i) F (x i)) := by
  apply parts_by_length hl (fun i a => diff a F (x i))
  intro a ha
  induction a generalizing x with
  | nil => exact hF.comp hx
  | cons g a ih =>
    rw [List.forall_mem_cons] at ha
    simp only [List.map_cons,diff_cons]
    exact (ih hx ha.2).sub (ih (hx.add ha.1) ha.2)

@[fun_prop] theorem meas_Q {F : ℝ → ℝ} (hF : Measurable F) : Measurable (Q F) :=
  mdiff measurable_id hF measurable_const

theorem parts_enc_injective : Function.Injective encodeParts := by
  intro l k h
  have h₁ : l.length = k.length := congrArg Prod.fst h
  have h₂ : (fun i => l.getD i 0) = (fun i => k.getD i 0) := congrArg Prod.snd h
  exact (chart_length l).symm.trans (by rw [h₁,h₂,chart_length])

instance partsSingleton : MeasurableSingletonClass (List ℝ) where
  measurableSet_singleton l := by
    have h := measurable_encode (measurableSet_singleton (encodeParts l))
    exact h.congr (by ext k; exact parts_enc_injective.eq_iff)

#print axioms parts_by_length
#print axioms meas_Q
end EHReflect
