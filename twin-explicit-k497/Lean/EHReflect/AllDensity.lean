import EHReflect.Realize

/-! Simultaneously realize every rank, in one bounded symmetric function
on the measurable disjoint union of all finite lists. -/
noncomputable section
namespace EHReflect.Limit
open MeasureTheory Filter Set Topology Moments

def assemble (d : ℕ → Parts → ℝ) (t : Parts) := d (t.length-1) t

theorem assemble_meas {d : ℕ → Parts → ℝ} (hd : ∀ n, Measurable (d n)) :
    Measurable (assemble d) := by
  intro U hU
  have he : assemble d ⁻¹' U =
      ⋃ n : ℕ, ((List.length : Parts → ℕ) ⁻¹' {n}) ∩ (d (n-1) ⁻¹' U) := by
    ext t
    simp [assemble]
  rw [he]
  exact MeasurableSet.iUnion fun n => (length_meas (measurableSet_singleton n)).inter (hd _ hU)

theorem assemble_symm {d : ℕ → Parts → ℝ} (hd : ∀ n, SymmetricTest (d n)) :
    SymmetricTest (assemble d) := by
  intro l k h
  rw [assemble,assemble,h.length_eq]
  exact hd _ _ _ h

variable {ι β : Type*} {u : Ultrafilter ι} {R : ℕ → ι → Row β Parts} {C : ℝ}

structure Family (u : Ultrafilter ι) (R : ℕ → ι → Row β Parts) (C : ℝ)
    (d : Parts → ℝ) : Prop where
  measurable : Measurable d
  bounds : ∀ l, 0 ≤ d l ∧ d l ≤ C
  symm : SymmetricTest d
  realizes : ∀ n, Realizes u (R n) n d

theorem Family.tests {d : Parts → ℝ} (h : Family u R C d) : AllTests d :=
  bounded_test ((h.bounds []).1.trans (h.bounds []).2) h.measurable h.bounds

theorem family_exists (hC : 0 ≤ C)
    (hb : ∀ n, Limited u (R n) n C)
    (hp : ∀ n, ∀ᶠ i in (u : Filter ι), (R n i).Pos)
    (hk : ∀ n, ∃ K : Set Parts, IsCompact K ∧ ∀ᶠ i in (u : Filter ι), Holds (R n i) (· ∈ K))
    (hi : ∀ n, Invariant u (R n) n) :
    ∃ d, Family u R C d := by
  choose d hm hd hs hr using fun n => (hb n).symmetric hC (hp n) (hk n) (hi n)
  refine ⟨assemble d,assemble_meas hm,fun l => hd _ l,assemble_symm hs,?_⟩
  intro n f hf
  have he : (∫ t, assemble d t * f t ∂simplex n 1) =
      ∫ t, d n t * f t ∂simplex n 1 := by
    apply integral_congr_ae
    filter_upwards [simplex_ae n 1] with t ht
    simp only [assemble,ht.1,Nat.add_sub_cancel]
  rw [he]
  exact hr n f hf

#print axioms family_exists
end EHReflect.Limit
