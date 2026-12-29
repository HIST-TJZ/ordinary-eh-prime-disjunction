import EHReflect.K91OppRawPoint
noncomputable section
namespace EHReflect.Arithmetic
open Short Limit Finset Set Moments

theorem maxPrime_prefix91 {X Y r : ℕ} (hY : RealColumn X Y) (hr : 2≤r)
    (hcard : Y.primeFactors.card=r) :
    ∃ p∈Y.primeFactors,(Y/p).Prime ∨ r≠2 := by
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by omega : 0<Y.primeFactors.card)
  refine ⟨p,hp,?_⟩
  by_cases hh : r=2
  · left
    have hD := Nat.dvd_of_mem_primeFactors hp
    have hR := hY.residual.div hD
    have hTcard : (Y/p).primeFactors.card=1 := by
      rw [Opened.leftover hY.sq hD,show p.primeFactors={p} from (Nat.prime_of_mem_primeFactors hp).primeFactors,
        card_sdiff (singleton_subset_iff.mpr hp),hcard,hh,Finset.card_singleton]
    exact (squarefree_rank_one hR.sq).mp hTcard
  · exact Or.inr hh

-- Choose one genuine maximum to leave as the sole head prime.
theorem maxPrime_choice91 {X Y r : ℕ} (hY : RealColumn X Y) (hr : 2≤r) (hcard : Y.primeFactors.card=r) :
    ∃ p∈Y.primeFactors, (∀ q∈Y.primeFactors,coord X q≤coord X p) ∧
      (Y/p).primeFactors.card=r-1 ∧
      (r:ℝ)*coord X p≥part (Real.log X) Y ∧
      part (Real.log X) (Y/p)≤((r:ℝ)-1)/r := by
  obtain ⟨p,hp,hmax⟩ := exists_max_image Y.primeFactors (coord X) (Finset.card_pos.mp (by omega : 0<Y.primeFactors.card))
  have hD := Nat.dvd_of_mem_primeFactors hp
  have hR := hY.residual.div hD
  have hp0 := (Nat.prime_of_mem_primeFactors hp).pos
  have hTcard : (Y/p).primeFactors.card=r-1 := by
    rw [Opened.leftover hY.sq hD,show p.primeFactors={p} from (Nat.prime_of_mem_primeFactors hp).primeFactors,
      card_sdiff (singleton_subset_iff.mpr hp),hcard,Finset.card_singleton]
  have hsum : part (Real.log X) Y = ∑ q∈Y.primeFactors,coord X q := by
    unfold coord
    rw [←part_product _ _ (fun p hp=>Nat.prime_of_mem_primeFactors hp),Nat.prod_primeFactors_of_squarefree hY.sq]
  have hmaxsum : part (Real.log X) Y≤(r:ℝ)*coord X p := by
    rw [hsum,←hcard,←nsmul_eq_mul,←sum_const]
    exact sum_le_sum hmax
  have hT : 0<Y/p := Nat.pos_of_ne_zero hR.sq.ne_zero
  have hprod : coord X p+part (Real.log X) (Y/p)=part (Real.log X) Y := by
    rw [coord,←part_mul (Real.log X) hp0 hT,Nat.mul_div_cancel' hD]
  have hRpos : 0<(r:ℝ) := by exact_mod_cast (by omega : 0<r)
  have hR1 : 0≤(r:ℝ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (by omega : 1≤r))
  refine ⟨p,hp,hmax,hTcard,hmaxsum,?_⟩
  apply (le_div_iff₀ hRpos).mpr
  have h := mul_le_mul_of_nonneg_left hY.part_le hR1
  nlinarith only [h,hmaxsum,hprod]

#print axioms maxPrime_choice91
end EHReflect.Arithmetic
