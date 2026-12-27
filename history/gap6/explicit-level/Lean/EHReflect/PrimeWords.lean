import EHReflect.OpenEstimate

/-! Reindexing the prefix over words of genuine prime factors.
A word determines its divisor on a squarefree integer. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset

def selections (Y k : ℕ) := (words Y.primeFactors k).filter List.Nodup

variable {Y k m : ℕ} {l : List ℕ} {S : Finset ℕ}

theorem selections_mem : l ∈ selections Y k ↔
    l.length = k ∧ l.Nodup ∧ l.toFinset ⊆ Y.primeFactors := by
  rw [selections,mem_filter,words_mem]
  have hh : l.toFinset ⊆ Y.primeFactors ↔ ∀ p ∈ l, p ∈ Y.primeFactors :=
    ⟨fun h _ hp => h (List.mem_toFinset.mpr hp),fun h _ hp => h _ (List.mem_toFinset.mp hp)⟩
  rw [hh]
  tauto

theorem word_product (hl : l.Nodup) : Short.val l.toFinset = l.prod := by
  rw [Short.val,List.prod_toFinset _ hl,List.map_id']

theorem factors_prime (Y : ℕ) : Primes Y.primeFactors :=
  fun _ h => Nat.prime_of_mem_primeFactors h

theorem val_dvd_iff (hn : Y ≠ 0) (hp : Primes S) :
    Short.val S ∣ Y ↔ S ⊆ Y.primeFactors := by
  rw [val_divides hp]
  exact ⟨fun h p he => Nat.mem_primeFactors.mpr ⟨hp p he,h p he,hn⟩,
    fun _h _ he => Nat.dvd_of_mem_primeFactors (_h he)⟩

theorem selection_dvd (hn : Y ≠ 0) (h : l ∈ selections Y k) : l.prod ∣ Y := by
  obtain ⟨_,ha,hb⟩ := selections_mem.mp h
  rw [← word_product ha]
  exact (val_dvd_iff hn (primes_mono (factors_prime Y) hb)).mpr hb

theorem selection_orders (hn : Squarefree Y) (h : l ∈ selections Y k) : l ∈ orders l.prod :=
  in_orders (hn.squarefree_of_dvd (selection_dvd hn.ne_zero h)) (fun _ hp =>
    Nat.prime_of_mem_primeFactors ((selections_mem.mp h).2.2 (List.mem_toFinset.mpr hp))) rfl

theorem orders_selections (h : m ∈ Y.divisors) (ht : l ∈ orders m) (hk : l.length = k) :
    l ∈ selections Y k := by
  obtain ⟨ha,hb⟩ := Nat.mem_divisors.mp h
  have he := orders_mem.mp ht
  refine selections_mem.mpr ⟨hk,he.nodup_iff.mpr (nodup_toList _),?_⟩
  intro p hp
  have hh := mem_toList.mp (he.mem_iff.mp (List.mem_toFinset.mp hp))
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hh,
    (Nat.dvd_of_mem_primeFactors hh).trans ha,hb⟩

theorem prefix_words (hn : Squarefree Y) (L : ℝ) (k : ℕ) (F : Parts → ℕ → ℝ) :
    prefixSum L k Y F = ∑ l ∈ selections Y k, (digits L l).prod * F (digits L l) (Y/l.prod) := by
  rw [prefixSum,sum_sigma']
  symm
  apply sum_bij (fun l _ => ⟨l.prod,l⟩)
  · intro l hl
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨selection_dvd hn.ne_zero hl,hn.ne_zero⟩,
      mem_filter.mpr ⟨selection_orders hn hl,(selections_mem.mp hl).1⟩⟩
  · intro l _ t _ he
    exact congrArg (fun z : Σ _ : ℕ, List ℕ => z.2) he
  · rintro ⟨m,l⟩ hl
    obtain ⟨hm,ht⟩ := mem_sigma.mp hl
    obtain ⟨ha,hb⟩ := mem_filter.mp ht
    refine ⟨l,orders_selections hm ha hb,?_⟩
    have he := order_prod ha (hn.squarefree_of_dvd (Nat.mem_divisors.mp hm).1)
    change (⟨l.prod,l⟩ : Σ _ : ℕ, List ℕ) = ⟨m,l⟩
    rw [he]
  · intro _ _
    rfl

#print axioms prefix_words
end EHReflect.Arithmetic
