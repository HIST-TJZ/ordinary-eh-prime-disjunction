import EHReflect.PrimeWords

/-! The disjointness restrictions become exactly the two sets of
residual prime factors on a pair of coprime squarefree integers. -/
noncomputable section
namespace EHReflect.Arithmetic.Opened
open Short Pack Finset

variable {Y Z p : ℕ} {L H A B U V : Finset ℕ}

theorem leftover (h : Squarefree Y) (hd : p ∣ Y) :
    (Y/p).primeFactors = Y.primeFactors \ p.primeFactors := by
  have hp : 0 < p := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero h.ne_zero)
  have he := Nat.primeFactors_div_gcd h hp.ne'
  rw [Nat.gcd_eq_right hd] at he
  exact he

theorem foot_factors {X : ℕ} (hp : p ∈ insert 1 (primes X)) :
    p.primeFactors = foot p := by
  rcases mem_insert.mp hp with rfl|ha
  · simp
  · rw [(prime_large _ _ _ ha).primeFactors,foot_eq ha]

theorem pairs_iff {z : Slots} : z ∈ Lane.pairs U ↔ total z ⊆ U := by
  simp only [Lane.pairs,mem_product,mem_powerset,total,union_subset_iff]

def separation (L H A B : Finset ℕ) :=
  Disjoint A B ∧ Disjoint H (A ∪ B) ∧ Disjoint L (H ∪ (A ∪ B))

theorem sdiff_iff : A ⊆ U \ V ↔ A ⊆ U ∧ Disjoint V A := by
  rw [disjoint_left]
  constructor
  · intro h
    exact ⟨fun _ he => (mem_sdiff.mp (h he)).1,fun _ h₁ h₂ => (mem_sdiff.mp (h h₂)).2 h₁⟩
  · rintro ⟨ha,hb⟩ p hp
    exact mem_sdiff.mpr ⟨ha hp,fun he => hb he hp⟩

theorem frame (hu : Disjoint U V) (s : Bool) :
    separation L H A B ∧ L ∪ ((if s then H else ∅) ∪ A) ⊆ U ∧
      (if s then ∅ else H) ∪ B ⊆ V ↔
    L ⊆ U ∧ (if s then H else ∅) ⊆ U \ L ∧ (if s then ∅ else H) ⊆ V ∧
    A ⊆ (U \ L) \ (if s then H else ∅) ∧ B ⊆ V \ (if s then ∅ else H) := by
  cases s
  · simp only [Bool.false_eq_true,if_false,empty_union,sdiff_empty,empty_subset,true_and,
      sdiff_iff,separation,disjoint_union_right,union_subset_iff]
    constructor
    · tauto
    · rintro ⟨hl,hh,⟨ha,hla⟩,hb,hhb⟩
      exact ⟨⟨hu.mono ha hb,⟨(hu.mono ha hh).symm,hhb⟩,hu.mono hl hh,hla,hu.mono hl hb⟩,
        ⟨hl,ha⟩,hh,hb⟩
  · simp only [if_true,empty_union,sdiff_empty,empty_subset,true_and,sdiff_iff,separation,
      disjoint_union_right,union_subset_iff]
    constructor
    · tauto
    · rintro ⟨hl,⟨hh,hlh⟩,⟨⟨ha,hla⟩,hha⟩,hb⟩
      exact ⟨⟨hu.mono ha hb,⟨hha,hu.mono hh hb⟩,hlh,hla,hu.mono hl hb⟩,⟨hl,hh,ha⟩,hb⟩

#print axioms frame
end EHReflect.Arithmetic.Opened
