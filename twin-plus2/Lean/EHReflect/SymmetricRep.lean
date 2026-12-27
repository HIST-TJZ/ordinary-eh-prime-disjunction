import EHReflect.RNBound
import EHReflect.ListMoves

/-! Canonicalization without choosing values on individual hyperplanes.
A measurable density stays unchanged on fully consistent orbits and is
set to zero only on the union of the exceptional orbits. -/
noncomputable section
namespace EHReflect.Limit
open Filter Topology MeasureTheory Set

def coherent (d : Parts → ℝ) : Set Parts := {l | ∀ s, d (walk s l) = d l}
def canonical (d : Parts → ℝ) : Parts → ℝ := (coherent d).indicator d

variable {d : Parts → ℝ} {C : ℝ} {n : ℕ}

theorem coherent_iff {l : Parts} : l ∈ coherent d ↔ ∀ k, l.Perm k → d k = d l := by
  constructor
  · intro h k hk
    obtain ⟨s,rfl⟩ := walk_transitive hk
    exact h s
  · intro h s
    exact h _ (walk_perm _ _).symm

theorem canonical_symm (d : Parts → ℝ) : SymmetricTest (canonical d) := by
  intro l k h
  have he : l ∈ coherent d ↔ k ∈ coherent d := by
    rw [coherent_iff,coherent_iff]
    exact ⟨fun h' x hx => (h' _ (h.trans hx)).trans (h' _ h).symm,
      fun h' x hx => (h' _ (h.symm.trans hx)).trans (h' _ h.symm).symm⟩
  by_cases hl : l ∈ coherent d
  · rw [canonical,indicator_of_mem hl,indicator_of_mem (he.mp hl)]
    exact ((coherent_iff.mp hl) _ h).symm
  rw [canonical,indicator_of_not_mem hl,indicator_of_not_mem (mt he.mpr hl)]

theorem canonical_meas (hd : Measurable d) : Measurable (canonical d) := by
  apply hd.indicator
  simp only [coherent,setOf_forall]
  exact MeasurableSet.iInter fun s => measurableSet_eq_fun (hd.comp (walk_meas s)) hd

theorem canonical_bounds (hC : 0 ≤ C) (h : ∀ l, 0 ≤ d l ∧ d l ≤ C) (l : Parts) :
    0 ≤ canonical d l ∧ canonical d l ≤ C := by
  by_cases hl : l ∈ coherent d
  · rw [canonical,indicator_of_mem hl]
    exact h _
  rw [canonical,indicator_of_not_mem hl]
  exact ⟨le_rfl,hC⟩

theorem move_ae (n i : ℕ) {p : Parts → Prop} (hp : ∀ᵐ l ∂simplex n 1, p l) :
    ∀ᵐ l ∂simplex n 1, p (move i l) := by
  by_cases hi : i ≤ n
  · filter_upwards [ae_bring hi zero_le_one le_rfl hp,simplex_ae n 1] with l hl h
    rw [move,if_pos (by omega : i < l.length)]
    exact hl
  filter_upwards [hp,simplex_ae n 1] with l hl h
  rw [move,if_neg (by omega : ¬ i < l.length)]
  exact hl

theorem canonical_ae (h : ∀ i ≤ n, ∀ᵐ l ∂simplex n 1, d (bring i l) = d l) :
    canonical d =ᵐ[simplex n 1] d := by
  have h₁ (i : ℕ) : ∀ᵐ l ∂simplex n 1, d (move i l) = d l := by
    by_cases hi : i ≤ n
    · filter_upwards [h i hi,simplex_ae n 1] with l hl h'
      rw [move,if_pos (by omega : i < l.length)]
      exact hl
    filter_upwards [simplex_ae n 1] with l h'
    rw [move,if_neg (by omega : ¬ i < l.length)]
  have h₂ (s : List ℕ) : ∀ᵐ l ∂simplex n 1, d (walk s l) = d l := by
    induction s with
    | nil => exact Eventually.of_forall fun _ => rfl
    | cons i s ih =>
      filter_upwards [move_ae n i ih,h₁ i] with l hl h'
      exact hl.trans h'
  filter_upwards [ae_all_iff.mpr h₂] with l hl
  exact indicator_of_mem (show l ∈ coherent d from hl) _

#print axioms canonical_ae
#print axioms canonical_symm
end EHReflect.Limit
