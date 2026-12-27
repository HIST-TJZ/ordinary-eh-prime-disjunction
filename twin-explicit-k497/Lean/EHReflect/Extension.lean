import EHReflect.BlockDivisors

/-! A small-prime subset S has two possible exclusions at each prime.
The assignment T selects the first slot, with forbidden coincidences
given coefficient zero. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

def active (o : Mode) (X : ℕ) (S T : Finset ℕ) :=
  (∏ p ∈ T, o.yFree X p) * (∏ p ∈ S \ T, o.zFree X p)

variable {o : Mode} {X n m : ℕ} {U V S T : Finset ℕ}

theorem binary_prod {P : Finset ℕ} {f : ℕ → ℝ} (hb : ∀ p, f p = 0 ∨ f p = 1) :
    (∏ p ∈ P, f p) = 0 ∨ (∏ p ∈ P, f p) = 1 := by
  by_cases he : ∀ p ∈ P, f p = 1
  · exact .inr (prod_eq_one he)
  push_neg at he
  obtain ⟨p,hp,hf⟩ := he
  exact .inl (prod_eq_zero hp ((hb p).resolve_right hf))

theorem active_binary (o : Mode) (X : ℕ) (S T : Finset ℕ) :
    o.active X S T = 0 ∨ o.active X S T = 1 := by
  unfold active
  rcases binary_prod (P:=T) (o.y_binary X) with h|h <;> simp only [h,zero_mul,one_mul]
  · exact .inl trivial
  exact binary_prod (o.z_binary X)

theorem active_clean (hs : S ⊆ Short.below (pre X)) (ht : T ⊆ S) (hm : clearSmall X m)
    (he : o.active X S T ≠ 0) : o.Clean X m T (S \ T) := by
  have hh := union_sdiff_of_subset ht
  constructor
  · rw [hh]
    exact primes_mono (prime_below _) hs
  · exact disjoint_sdiff_self_right
  · rw [hh]
    exact fun _ hp => hm _ (hs hp)
  · intro p hp
    refine (o.y_binary X p).resolve_left fun e => he ?_
    rw [active,prod_eq_zero hp e,zero_mul]
  · intro p hp
    refine (o.z_binary X p).resolve_left fun e => he ?_
    rw [active,prod_eq_zero hp e,mul_zero]

theorem hit_open (o : Mode) (X n : ℕ) (hs : Primes S) :
    (∏ p ∈ S, o.hit X n p) =
      ∑ T ∈ S.powerset, o.active X S T * o.event X n T (S \ T) := by
  unfold hit
  rw [prod_add]
  apply sum_congr rfl
  intro T ht
  rw [active,event,prod_mul_distrib,prod_mul_distrib,
    prod_divides (primes_mono hs (mem_powerset.mp ht)),
    prod_divides (primes_mono hs sdiff_subset)]
  ring

theorem risk_open (o : Mode) (X : ℕ) (S : Finset ℕ) :
    (∏ p ∈ S, risk X p) = ∑ T ∈ S.powerset, o.active X S T / tot S := by
  simp only [risk,prod_div_distrib,roots_count o,prod_add,← Finset.sum_div,active,tot]

theorem extension_open (o : Mode) (X n : ℕ) (hu : Primes U) (hv : Primes V) (hs : Primes S) :
    o.event X n U V * (∏ p ∈ S, o.hit X n p) =
      ∑ T ∈ S.powerset, o.active X S T * o.event X n (U ∪ T) (V ∪ (S \ T)) := by
  rw [hit_open o X n hs,mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [← event_mul o X n hu hv (primes_mono hs (mem_powerset.mp hT))
    (primes_mono hs sdiff_subset)]
  ring

theorem extended_clean (o : Mode) (h : U ∪ V ⊆ eligible X m) (hd : Disjoint U V)
    (hs : S ⊆ Short.below (pre X)) (ht : T ⊆ S) (hm : clearSmall X m)
    (he : o.active X S T ≠ 0) :
    o.Clean X m (U ∪ T) (V ∪ (S \ T)) := by
  apply clean_join (o.clean_of_eligible h hd) (active_clean hs ht hm he)
  rw [union_sdiff_of_subset ht]
  exact (eligible_below X m).mono h hs

theorem joined_eq (U V : Finset ℕ) (ht : T ⊆ S) :
    U ∪ T ∪ (V ∪ (S \ T)) = U ∪ V ∪ S := by
  rw [show U ∪ T ∪ (V ∪ (S \ T)) = U ∪ V ∪ (T ∪ (S \ T)) by
    ext p; simp only [mem_union]; tauto,union_sdiff_of_subset ht]

#print axioms extension_open
#print axioms risk_open
#print axioms extended_clean
end EHReflect.Arithmetic.Mode
