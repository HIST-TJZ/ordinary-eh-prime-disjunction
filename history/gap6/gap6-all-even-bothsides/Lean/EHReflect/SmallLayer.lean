import EHReflect.APInterval

/-! Opening all alternatives for a fixed subset of small primes.
At this stage both the modulus and its prime endpoints are concrete. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Short Finset

def layerFee (o : Mode) (X m q : ℕ) (S : Finset ℕ) :=
  (2:ℝ)^S.card * o.endsError X m (q*Short.val S)
def fee (o : Mode) (X m q : ℕ) :=
  ∑ S ∈ deck (Short.below (pre X)) (layers X), o.layerFee X m q S

theorem layerFee_nn (o : Mode) (X m q : ℕ) (S : Finset ℕ) : 0 ≤ o.layerFee X m q S :=
  mul_nonneg (by positivity) (endsError_nn _ _ _ _)
theorem fee_nn (o : Mode) (X m q : ℕ) : 0 ≤ o.fee X m q :=
  sum_nonneg fun _ _ => layerFee_nn _ _ _ _ _

structure Sift (o : Mode) (X m : ℕ) : Prop extends Location o X m where
  unit : clearSmall X m
  long : pre X ≤ o.leftEnd X m

variable {o : Mode} {X m : ℕ} {U V S T : Finset ℕ}

theorem Sift.clear_prime (h : o.Sift X m) {p : ℕ} (hp : p ∈ o.primeInterval X m) :
    clearSmall X p := by
  intro l hl hd
  have h₁ := below_mem.mp hl
  have h₂ := prime_interval.mp hp
  have he := (Nat.prime_dvd_prime_iff_eq h₁.1 h₂.2).mp hd
  exact (not_le_of_gt (interval_mem.mp h₂.1).1) (he ▸ h₁.2.trans h.long)

theorem Sift.extended (h : o.Sift X m) (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V)
    (hs : S ⊆ Short.below (pre X)) (ht : T ⊆ S) :
    |o.active X S T * o.primeSum X m
        (fun n => o.event X n (U ∪ T) (V ∪ (S \ T))) -
      o.volume X m / tot (U ∪ V) * (o.active X S T / tot S)| ≤
      o.endsError X m (Short.val (U ∪ V)*Short.val S) := by
  rcases o.active_binary X S T with ha|ha
  · rw [ha,zero_mul,zero_div,mul_zero,sub_zero,abs_zero]
    exact endsError_nn _ _ _ _
  have he := extended_clean o hu hd hs ht h.unit (by rw [ha]; norm_num)
  have hh := he.AP h.toLocation
  have hd' := (eligible_below X m).mono hu hs
  rw [joined_eq U V ht,val_union hd',tot_union hd'] at hh
  rw [ha,one_mul,div_mul_div_comm,mul_one]
  exact hh

theorem Sift.one_layer (h : o.Sift X m) (hu : U ∪ V ⊆ eligible X m) (hd : Disjoint U V)
    (hs : S ⊆ Short.below (pre X)) :
    |o.primeSum X m (fun n => o.event X n U V * (∏ p ∈ S, o.hit X n p)) -
      o.volume X m / tot (U ∪ V) * (∏ p ∈ S, risk X p)| ≤
      o.layerFee X m (Short.val (U ∪ V)) S := by
  have hc := o.clean_of_eligible hu hd
  let g := fun T n => o.active X S T * o.event X n (U ∪ T) (V ∪ (S \ T))
  have hh : (fun n => o.event X n U V * (∏ p ∈ S, o.hit X n p)) =
      fun n => ∑ T ∈ S.powerset, g T n :=
    funext fun n => extension_open _ _ _ hc.left hc.right (primes_mono (prime_below _) hs)
  rw [hh,primeSum_sum o X m S.powerset g,risk_open o,mul_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let c := o.endsError X m (Short.val (U ∪ V)*Short.val S)
  have he : o.layerFee X m (Short.val (U ∪ V)) S = ∑ _ ∈ S.powerset, c := by
    rw [sum_const,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
    rfl
  rw [he]
  apply sum_le_sum
  intro T hT
  unfold g
  rw [primeSum_mul]
  exact h.extended hu hd hs (mem_powerset.mp hT)

#print axioms Sift.one_layer
end EHReflect.Arithmetic.Mode
