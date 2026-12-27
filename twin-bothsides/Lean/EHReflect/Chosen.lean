import EHReflect.Routed

/-! Matching the opened index with the prefix and the two residual
divisor sets, including the optional marked prime. -/
noncomputable section
namespace EHReflect.Arithmetic.Test
open Short Pack Finset Opened

variable {X m Y Z k p : ℕ} {K : Finset ℕ} {z : Data} {J : Test}

theorem useY_mem (J : Test) (h : p ∈ insert 1 (primes X)) :
    J.useY p ∈ insert 1 (primes X) := by
  unfold useY
  split
  · exact h
  · exact mem_insert_self _ _

theorem useZ_mem (J : Test) (h : p ∈ insert 1 (primes X)) :
    J.useZ p ∈ insert 1 (primes X) := by
  unfold useZ
  split
  · exact mem_insert_self _ _
  · exact h

theorem foot_y (J : Test) (p : ℕ) :
    foot (J.useY p) = if J.side then foot p else ∅ := by simp [useY,apply_ite foot]
theorem foot_z (J : Test) (p : ℕ) :
    foot (J.useZ p) = if J.side then ∅ else foot p := by simp [useZ,apply_ite foot]

def chosen (J : Test) (Y Z k : ℕ) (K : Finset ℕ) (z : Data) :=
  z.1 ∈ selections Y k ∧ z.2.1 ∈ K ∧
    (J.useY z.2.1 ∣ Y/z.1.prod ∧ J.useZ z.2.1 ∣ Z) ∧
    z.2.2.1 ∈ Lane.pairs (Y/z.1.prod/J.useY z.2.1).primeFactors ∧
    z.2.2.2 ∈ Lane.pairs (Z/J.useZ z.2.1).primeFactors

theorem selection_leftover {l : List ℕ} (hy : Squarefree Y) (hl : l ∈ selections Y k) :
    (Y/l.prod).primeFactors = Y.primeFactors \ l.toFinset := by
  rw [leftover hy (selection_dvd hy.ne_zero hl)]
  have hh := selections_mem.mp hl
  have he : l.prod.primeFactors = l.toFinset := by
    rw [← word_product hh.2.1,val_factors (primes_mono (factors_prime _) hh.2.2)]
  rw [he]

theorem chosen_iff (h : Routed X m Y Z) (hk : K ⊆ insert 1 (primes X)) :
    active X m k K J.side Y Z z ↔ J.chosen Y Z k K z := by
  rw [active_iff h hk,firstSet,lastSet,frame h.diff,← foot_y,← foot_z]
  have ha (hl : z.1 ∈ selections Y k) (hp : z.2.1 ∈ K) :
      (foot (J.useY z.2.1) ⊆ Y.primeFactors \ z.1.toFinset ∧
        foot (J.useZ z.2.1) ⊆ Z.primeFactors ∧
        total z.2.2.1 ⊆ (Y.primeFactors \ z.1.toFinset) \ foot (J.useY z.2.1) ∧
        total z.2.2.2 ⊆ Z.primeFactors \ foot (J.useZ z.2.1)) ↔
      (J.useY z.2.1 ∣ Y/z.1.prod ∧ J.useZ z.2.1 ∣ Z) ∧
        z.2.2.1 ∈ Lane.pairs (Y/z.1.prod/J.useY z.2.1).primeFactors ∧
        z.2.2.2 ∈ Lane.pairs (Z/J.useZ z.2.1).primeFactors := by
    have h₁ := J.useY_mem (hk hp)
    have h₂ := J.useZ_mem (hk hp)
    have ht := h.y.squarefree_of_dvd (Nat.div_dvd_of_dvd (selection_dvd h.y.ne_zero hl))
    rw [← selection_leftover h.y hl,← foot_dvd h₁ ht.ne_zero,← foot_dvd h₂ h.z.ne_zero,
      ← and_assoc, and_congr_right_iff]
    rintro ⟨hd,hz⟩
    rw [pairs_iff,pairs_iff,leftover ht hd,leftover h.z hz,foot_factors h₁,foot_factors h₂]
  constructor
  · rintro ⟨hl,hp,hn,hu,he⟩
    have hh := selections_mem.mpr ⟨hl,hn,hu⟩
    exact ⟨hh,hp,(ha hh hp).mp he⟩
  · rintro ⟨hl,hp,he⟩
    obtain ⟨hl',hn,hu⟩ := selections_mem.mp hl
    exact ⟨hl',hp,hn,hu,(ha hl hp).mpr he⟩

#print axioms chosen_iff
end EHReflect.Arithmetic.Test
