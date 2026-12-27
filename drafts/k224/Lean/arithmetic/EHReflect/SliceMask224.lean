import EHReflect.DynamicMask224

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Short Finset Arithmetic Filter Topology
open scoped Classical

def eligible224 (X : ℕ) (d : ℝ) :=
  (primes X).filter fun p => d≤part (Real.log X) p ∧ part (Real.log X) p<49/100

def deterministic224 (X : ℕ) (d a b : ℝ) :=
  (eligible224 X d).filter fun p => a≤part (Real.log X) p ∧ part (Real.log X) p≤b

def random224 (X : ℕ) (d a b : ℝ) := eligible224 X d\deterministic224 X d a b

theorem deterministic_sub (X : ℕ) (d a b : ℝ) : deterministic224 X d a b⊆eligible224 X d := filter_subset _ _
theorem random_disjoint (X : ℕ) (d a b : ℝ) :
    Disjoint (deterministic224 X d a b) (random224 X d a b) := disjoint_sdiff

theorem eligible_sub (X : ℕ) (d : ℝ) : eligible224 X d⊆primes X := filter_subset _ _
theorem random_sub (X : ℕ) (d a b : ℝ) : random224 X d a b⊆primes X :=
  sdiff_subset.trans (eligible_sub _ _)

theorem required_sub {X Y : ℕ} {d a b : ℝ}
    (hY : Y.primeFactors⊆primes X)
    (hmin : ∀ p∈Y.primeFactors,d≤part (Real.log X) p) :
    required X Y (deterministic224 X d a b)⊆random224 X d a b := by
  intro p hp
  obtain ⟨hp,hp0⟩ := mem_sdiff.mp hp
  obtain ⟨hp,hlt⟩ := mem_filter.mp hp
  exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hY hp,hmin p hp,hlt⟩,hp0⟩

theorem large_other {X Y p : ℕ} (hY : Squarefree Y) (hcard : Y.primeFactors.card=3)
    (hp : p∈Y.primeFactors) (hsmall : part (Real.log X) p≤9/1000)
    (hsum : 99/100≤part (Real.log X) Y) :
    ∃ q∈Y.primeFactors,q≠p ∧ 49/100≤part (Real.log X) q := by
  by_contra! hh
  have hsub : (Y.primeFactors.erase p).card=2 := by
    rw [card_erase_of_mem hp,hcard]
  have hrest : ∑ q∈Y.primeFactors.erase p,part (Real.log X) q ≤
      (2:ℝ)*(49/100) := by
    calc
      _ ≤ ∑ q∈Y.primeFactors.erase p,(49/100:ℝ) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨hne,hq⟩ := mem_erase.mp hq
        exact (hh q hq hne).le
      _ = _ := by rw [sum_const,hsub,nsmul_eq_mul];norm_num
  have htotal : part (Real.log X) Y =
      part (Real.log X) p+(∑ q∈Y.primeFactors.erase p,part (Real.log X) q) := by
    rw [← parts_sum _ hY]
    unfold parts
    rw [sum_mapped_toList,← sum_erase_add _ _ hp,add_comm]
  linarith only [htotal,hrest,hsmall,hsum]

theorem slice_required_card {X Y : ℕ} {d a b : ℝ}
    (hY : Squarefree Y) (hcard : Y.primeFactors.card=3) (hP : Y.primeFactors⊆primes X)
    (hmin : ∀ p∈Y.primeFactors,d≤part (Real.log X) p)
    (hsum : 99/100≤part (Real.log X) Y) (hb : b≤9/1000)
    (hband : ∃ p∈Y.primeFactors,a≤part (Real.log X) p ∧ part (Real.log X) p≤b) :
    (required X Y (deterministic224 X d a b)).card≤1 := by
  obtain ⟨p,hp,hpa,hpb⟩ := hband
  obtain ⟨q,hq,hne,hqbig⟩ := large_other hY hcard hp (hpb.trans hb) hsum
  have hp0 : p∈deterministic224 X d a b := by
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hP hp,hmin p hp,by linarith only [hpb,hb]⟩,hpa,hpb⟩
  exact required_card hcard hp hp0 hq hqbig hne.symm

#print axioms slice_required_card
end EHReflect.Resolution.Triangle224
