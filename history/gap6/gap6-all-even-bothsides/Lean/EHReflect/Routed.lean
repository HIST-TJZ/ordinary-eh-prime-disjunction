import EHReflect.ResidualSets

/-! Local conditions on the two remaining columns. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Pack Finset Opened

structure Routed (X m Y Z : ℕ) : Prop where
  y : Squarefree Y
  z : Squarefree Z
  first : Y.primeFactors ⊆ eligible X m
  last : Z.primeFactors ⊆ eligible X m
  diff : Disjoint Y.primeFactors Z.primeFactors

namespace Opened

variable {X m Y Z k p : ℕ} {K : Finset ℕ} {z : Data} {s : Bool}

theorem index_iff (X k : ℕ) (K : Finset ℕ) (hk : K ⊆ insert 1 (primes X)) (z : Data) :
    z ∈ (expansion X k K).idx ↔ z.1.length = k ∧ z.2.1 ∈ K ∧
      (expansion X k K).supp z ⊆ primes X := by
  constructor
  · intro h
    exact ⟨(words_mem.mp (expansion_mem.mp h).1).1,(expansion_mem.mp h).2.1,
      (expansion_valid hk k).supports _ h⟩
  · rintro ⟨hl,hp,hs⟩
    change z.1.toFinset ∪ (foot z.2.1 ∪ (total z.2.2.1 ∪ total z.2.2.2)) ⊆ primes X at hs
    simp only [total,union_subset_iff] at hs
    exact expansion_mem.mpr ⟨words_mem.mpr ⟨hl,fun _ h => hs.1 (List.mem_toFinset.mpr h)⟩,
      hp,slots_mem.mpr hs.2.2.1,slots_mem.mpr hs.2.2.2⟩

def active (X m k : ℕ) (K : Finset ℕ) (s : Bool) (Y Z : ℕ) (z : Data) :=
  z ∈ (expansion X k K).live X m ∧ Short.val (firstSet s z) ∣ Y ∧ Short.val (lastSet s z) ∣ Z

theorem active_iff (h : Routed X m Y Z) (hk : K ⊆ insert 1 (primes X)) :
    active X m k K s Y Z z ↔ z.1.length = k ∧ z.2.1 ∈ K ∧ z.1.Nodup ∧
      separation z.1.toFinset (foot z.2.1) (total z.2.2.1) (total z.2.2.2) ∧
      firstSet s z ⊆ Y.primeFactors ∧ lastSet s z ⊆ Z.primeFactors := by
  constructor
  · rintro ⟨hz,hy,hw⟩
    obtain ⟨hi,ho,he⟩ := live_mem.mp hz
    have ha := (index_iff X k K hk z).mp hi
    rw [← joint X k K s z,union_subset_iff] at he
    exact ⟨ha.1,ha.2.1,(expansion_ok.mp ho).1,(expansion_ok.mp ho).2,
      (val_dvd_iff h.y.ne_zero (primes_mono (eligible_primes _ _) he.1)).mp hy,
      (val_dvd_iff h.z.ne_zero (primes_mono (eligible_primes _ _) he.2)).mp hw⟩
  · rintro ⟨hl,hp,hn,hd,hy,hw⟩
    have ha := hy.trans h.first
    have hb := hw.trans h.last
    have hs : (expansion X k K).supp z ⊆ eligible X m := by
      rw [← joint X k K s z]
      exact union_subset ha hb
    exact ⟨live_mem.mpr ⟨(index_iff _ _ _ hk _).mpr ⟨hl,hp,hs.trans (filter_subset _ _)⟩,
      expansion_ok.mpr ⟨hn,hd⟩,hs⟩,
      (val_dvd_iff h.y.ne_zero (primes_mono (eligible_primes _ _) ha)).mpr hy,
      (val_dvd_iff h.z.ne_zero (primes_mono (eligible_primes _ _) hb)).mpr hw⟩

theorem foot_dvd (h : p ∈ insert 1 (primes X)) (hy : Y ≠ 0) :
    p ∣ Y ↔ foot p ⊆ Y.primeFactors := by
  have hh := (point_valid (X:=X) (Subset.refl (insert 1 (primes X)))).supports p h
  simpa only [foot_val] using
    (val_dvd_iff hy (primes_mono (prime_large _ _) (show foot p ⊆ primes X from hh)))

#print axioms active_iff
end Opened
end EHReflect.Arithmetic
