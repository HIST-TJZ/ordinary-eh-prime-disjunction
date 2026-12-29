import EHReflect.PackClean

/-! The complete comparison after opening the arithmetic weights.
It is required to check the level only on nonzero terms. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

variable {α : Type*} {P : Pack α} {o : Mode} {X m j : ℕ} {B M δ : ℝ}
    {a : α → ℝ} {U V : α → Finset ℕ}

structure Assign (P : Pack α) (U V : α → Finset ℕ) (X m : ℕ) : Prop where
  joint : ∀ i ∈ P.live X m, U i ∪ V i = P.supp i
  apart : ∀ i ∈ P.live X m, Disjoint (U i) (V i)

def Fits (P : Pack α) (o : Mode) (X m : ℕ) (δ : ℝ) (a : α → ℝ) :=
  ∀ i ∈ P.live X m, a i ≠ 0 →
    Real.log (Short.val (P.supp i)) ≤ (1-o.loss-δ)*Real.log X

def dispatch (P : Pack α) (U V : α → Finset ℕ) (o : Mode) (X m : ℕ) (a : α → ℝ) :=
  ∑ i ∈ P.live X m, a i * o.screened X m (U i) (V i)

def payCost (δ : ℝ) (j X : ℕ) (B : ℝ) := Mode.modelCost δ j X + dropCost X B

theorem payRapid (he : OrdinaryEH) {f : Scale} (h : Slow f) (δ : ℝ) (j : ℕ) :
    Rapid (fun X => payCost δ j X (f X)) :=
  (Mode.ordinary_model he δ j).plus (dropRapid h)

theorem Valid.on_live (v : P.Valid X j) (h : o.Room X m δ) (hu : P.Assign U V X m)
    (hn : 0 ≤ M) (ha : ∀ i ∈ P.idx, |a i| ≤ M) (hl : P.Fits o X m δ a) :
    |P.dispatch U V o X m a - normalVolume X m *
      ∑ i ∈ P.live X m, a i * (1/Short.val (P.supp i))| ≤
      M * (Mode.modelCost δ j X * (X/m)) := by
  let I := (P.live X m).filter fun i => a i ≠ 0
  have hi : I ⊆ P.live X m := filter_subset _ _
  have hh : I ⊆ P.idx := hi.trans (filter_subset _ _)
  have he : Mode.Config I U V o X m j δ := by
    constructor
    · intro i hI
      rw [hu.joint _ (hi hI)]
      exact (live_mem.mp (hi hI)).2.2
    · exact fun i hI => hu.apart i (hi hI)
    · intro n hp
      have h₁ : I.filter (fun i => Short.val (U i ∪ V i) = n) =
          I.filter (fun i => Short.val (P.supp i) = n) := by
        apply filter_congr
        intro i hI
        rw [hu.joint _ (hi hI)]
      rw [h₁]
      exact v.fibre hh n hp
    · intro i hI
      rw [hu.joint _ (hi hI)]
      exact hl i (hi hI) (mem_filter.mp hI).2
  have h₁ (f : α → ℝ) :
      ∑ i ∈ I, a i * f i = ∑ i ∈ P.live X m, a i * f i := by
    apply sum_subset hi
    intro i hi' he'
    have hz : a i = 0 := Classical.byContradiction fun e => he' (mem_filter.mpr ⟨hi',e⟩)
    rw [hz,zero_mul]
  have ht := h.weight he hn (a:=a) fun i hI => ha i (hh hI)
  rw [h₁ (fun i => o.screened X m (U i) (V i)),h₁ (fun i => 1/(Short.val (U i ∪ V i):ℝ))] at ht
  have h₂ : (∑ i ∈ P.live X m, a i * (1/(Short.val (U i ∪ V i):ℝ))) =
      ∑ i ∈ P.live X m, a i * (1/(Short.val (P.supp i):ℝ)) := by
    apply sum_congr rfl
    intro i hi'
    rw [hu.joint _ hi']
  rw [h₂] at ht
  exact ht

theorem Bound.compare (g : P.Bound X B) (v : P.Valid X j) (h : o.Room X m δ)
    (hu : P.Assign U V X m) (hn : 0 ≤ M) (ha : ∀ i ∈ P.idx, |a i| ≤ M)
    (hl : P.Fits o X m δ a) :
    |P.dispatch U V o X m a - normalVolume X m * P.forecast a| ≤
      M * (payCost δ j X B * (X/m)) := by
  have hh := v.on_live h hu hn ha hl
  refine (abs_sub_le _ (normalVolume X m *
      ∑ i ∈ P.live X m, a i * (1/Short.val (P.supp i))) _).trans ?_
  obtain ⟨hu',hv⟩ := normalVolume_bounds h.multi m
  rw [← mul_sub,abs_mul,abs_of_nonneg hu']
  have he := mul_le_mul hv (g.restrict v h.toBand hn ha) (abs_nonneg _) (by positivity)
  exact (add_le_add hh he).trans (le_of_eq (by unfold payCost; ring))

#print axioms Bound.compare
end EHReflect.Arithmetic.Pack
