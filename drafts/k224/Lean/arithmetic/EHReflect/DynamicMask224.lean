import EHReflect.Thin57

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Short Finset Arithmetic
open Thin57 (ticket toll toll_pos heat)
open scoped Classical

def required (X Y : ℕ) (D0 : Finset ℕ) :=
  (Y.primeFactors.filter fun p=>part (Real.log X) p<49/100)\D0

theorem required_card {X Y : ℕ} {D0 : Finset ℕ} (hY : Y.primeFactors.card=3)
    {p q : ℕ} (hp : p∈Y.primeFactors) (hp0 : p∈D0)
    (hq : q∈Y.primeFactors) (hqbig : 49/100≤part (Real.log X) q) (hne : p≠q) :
    (required X Y D0).card≤1 := by
  have hsub : required X Y D0⊆Y.primeFactors\{p,q} := by
    intro t ht
    have ha := mem_sdiff.mp ht
    have hb := mem_filter.mp ha.1
    apply mem_sdiff.mpr
    refine ⟨hb.1,?_⟩
    intro hc
    rcases mem_insert.mp hc with rfl|hu
    · exact ha.2 hp0
    · obtain rfl := mem_singleton.mp hu
      exact not_lt_of_ge hqbig hb.2
  have he : {p,q}⊆Y.primeFactors := by
    intro t ht
    rcases mem_insert.mp ht with rfl|he
    · exact hp
    · obtain rfl := mem_singleton.mp he; exact hq
  have hc := card_le_card hsub
  have hsum := card_sdiff_add_card_eq_card he
  rw [hY,card_insert_of_not_mem (by simpa using hne),card_singleton] at hsum
  omega

theorem dynamic_cover {X T Y : ℕ} {r : ℝ} {P D0 : Finset ℕ}
    (hr : 0<r) (hr' : r≤501/1000) (hX : 0<Real.log X)
    (hT : T.Prime) (hT' : r≤part (Real.log X) T)
    (hY : Y.primeFactors⊆primes X)
    (hP : Primes P) (h0 : Primes D0) (hd : Disjoint D0 P)
    (hs : required X Y D0⊆P) (hcard : (required X Y D0).card≤1)
    (hkeep0 : 12/25≤Thin.keep D0) (hkeepS : 999/1000≤Thin.keep (required X Y D0))
    (heuler : 4/11≤(∏ p∈P\required X Y D0,(1-heat/(p:ℝ)))) :
    1≤toll*(∑ D∈P.powerset,ticket P D*Thin.keep (D0∪D)*(jointPay X r (D0∪D) T Y)^2) := by
  apply (div_le_iff₀' toll_pos).mp
  refine (Thin57.deterministic_fee_floor hP h0 hd hs hcard hkeep0 hkeepS heuler).trans ?_
  apply sum_le_sum
  intro D hD
  by_cases h : required X Y D0⊆D
  · have hy : ∀ p∈Y.primeFactors,p∉D0∪D → 49/100≤part (Real.log X) p := by
      intro p hp hpn
      by_contra! hlt
      have hp0 : p∉D0 := fun hp0=>hpn (mem_union_left _ hp0)
      have hreq : p∈required X Y D0 := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hp,hlt⟩,hp0⟩
      exact hpn (mem_union_right _ (h hreq))
    rw [if_pos h,joint_unit hr hr' hX hT hT' hY hy,one_pow,mul_one]
  · rw [if_neg h]
    exact mul_nonneg (mul_nonneg (Thin57.ticket_nn _ _)
      (Thin.keep_nn (fun p hp=>(mem_union.mp hp).elim (h0 p) (fun hp=>hP p (mem_powerset.mp hD hp)))))
      (sq_nonneg _)

#print axioms required_card
#print axioms dynamic_cover
end EHReflect.Resolution.Triangle224
