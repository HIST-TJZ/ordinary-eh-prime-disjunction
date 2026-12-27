import EHReflect.SliceRows224

noncomputable section
namespace EHReflect.Resolution.Triangle224
open Short Finset Arithmetic Limit Filter Topology MeasureTheory
open Thin57 (ticket toll toll_pos heat)
open scoped Classical

theorem slice_condition {X Y : ℕ} {d a b : ℝ}
    (hY : RealColumn X Y) (hlog : Real.log 3/Real.log X≤1/100)
    (hd : d≤1) (hb : b≤9/1000) (hi : sliceIndicator d a b (parts (Real.log X) Y)≠0) :
    required X Y (deterministic224 X d a b)⊆random224 X d a b ∧
      (required X Y (deterministic224 X d a b)).card≤1 := by
  unfold sliceIndicator at hi
  split at hi
  · rename_i hh
    obtain ⟨hcard,hmin,hband⟩ := hh
    rw [prime_parts_length] at hcard
    have hmin' (p) (hp : p∈Y.primeFactors) : d≤part (Real.log X) p :=
      (least_ge hd).mp hmin _ (List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩)
    obtain ⟨z,hz,ha,hb'⟩ := hband
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    have hsum : 99/100≤part (Real.log X) Y := by linarith only [(abs_le.mp hY.near).1,hlog]
    exact ⟨required_sub hY.primes_mem hmin',slice_required_card hY.sq hcard hY.primes_mem hmin' hsum hb
      ⟨p,mem_toList.mp hp,ha,hb'⟩⟩
  · exact (hi rfl).elim

theorem mask_budget_eventual {L : ℕ} (he : EHAt L) {d t : ℝ}
    (hd : (2:ℝ)^(-78:ℤ)≤d) (hd' : d≤49/100) (ht : 0<t) (ht' : (201/100:ℝ)*t≤1) :
    ∀ᶠ X : ℕ in atTop,
      12/25≤Thin.keep (deterministic224 X d ((99/100)*t) ((201/100)*t)) ∧
      ∀ S⊆random224 X d ((99/100)*t) ((201/100)*t),S.card≤1 →
        999/1000≤Thin.keep S ∧
        4/11≤(∏ p∈random224 X d ((99/100)*t) ((201/100)*t)\S,(1-heat/(p:ℝ))) := by
  filter_upwards [deterministic_mass_eventual he ht ht',eligible_mass_eventual he hd hd',
    primes_large_eventual] with X hD hP hlarge
  refine ⟨Thin57.keep_band_lower (fun p hp=>hlarge p ((deterministic_sub _ _ _ _).trans (eligible_sub _ _) hp)) hD,?_⟩
  intro S hS hc
  constructor
  · have h := Finset.card_le_one.1 hc
    by_cases hn : S.Nonempty
    · obtain ⟨p,hp⟩ := hn
      have heq : S={p} := by
        ext q
        constructor
        · intro hq
          rw [mem_singleton]
          exact h q hq p hp
        · intro hq
          obtain rfl := mem_singleton.mp hq
          exact hp
      rw [heq,Thin.keep,prod_singleton]
      have hp' := hlarge p ((random_sub _ _ _ _) (hS hp))
      have hh := one_div_le_one_div_of_le (by norm_num : 0<(1000:ℝ)) hp'
      linarith only [hh]
    · have hS0 : S=∅ := not_nonempty_iff_eq_empty.mp hn
      simp [hS0,Thin.keep]
      <;> norm_num
  · apply Thin57.random_euler_lower
    · intro p hp
      exact hlarge p ((random_sub _ _ _ _) (mem_sdiff.mp hp).1)
    · exact (sum_le_sum_of_subset_of_nonneg
        ((sdiff_subset (s:=random224 X d ((99/100)*t) ((201/100)*t)) (t:=S)).trans
          (sdiff_subset (s:=eligible224 X d) (t:=deterministic224 X d ((99/100)*t) ((201/100)*t))))
        (fun p _ _=>by positivity)).trans hP

theorem actual_slice_cover {X k : ℕ} {o : Mode} {r d t : ℝ} {f g : Parts→ℝ}
    (ho : o.Allowed) (hr : 0<r) (hr' : r≤501/1000) (hX : 0<Real.log X)
    (hd : d≤1) (ht : (201/100:ℝ)*t≤9/1000)
    (hlog : Real.log 3/Real.log X≤1/100) (hf : ∀ x,0≤f x)
    (hhead : ∀ x T,PrefixRoom X k x T → ResidualInt X T → T.Prime →
      part (Real.log X) T*g (part (Real.log X) T::x)≠0 →
      r≤part (Real.log X) T ∧ part (Real.log X) T*g (part (Real.log X) T::x)≤f x)
    (hkeep : 12/25≤Thin.keep (deterministic224 X d ((99/100)*t) ((201/100)*t)))
    (hbudget : ∀ S⊆random224 X d ((99/100)*t) ((201/100)*t),S.card≤1 →
      999/1000≤Thin.keep S ∧
        4/11≤(∏ p∈random224 X d ((99/100)*t) ((201/100)*t)\S,(1-heat/(p:ℝ)))) :
    o.flipCharge X k (fun x T Y=>
      (if T.Prime then part (Real.log X) T*g (part (Real.log X) T::x) else 0)*
      sliceIndicator d ((99/100)*t) ((201/100)*t) (parts (Real.log X) Y))≤
      toll*(∑ D∈(random224 X d ((99/100)*t) ((201/100)*t)).powerset,
        ticket (random224 X d ((99/100)*t) ((201/100)*t)) D*
          (Thin.keep (deterministic224 X d ((99/100)*t) ((201/100)*t)∪D)*
            o.flipCharge X k (fun x T Y=> f x*(jointPay X r (deterministic224 X d ((99/100)*t) ((201/100)*t)∪D) T Y)^2))) := by
  let P := random224 X d ((99/100)*t) ((201/100)*t)
  let D0 := deterministic224 X d ((99/100)*t) ((201/100)*t)
  have hP : Primes P := primes_mono (prime_large _ _) (random_sub _ _ _ _)
  have h0 : Primes D0 := primes_mono (prime_large _ _) ((deterministic_sub _ _ _ _).trans (eligible_sub _ _))
  have hdis : Disjoint D0 P := random_disjoint _ _ _ _
  -- distribute weight inside actual board charge
  change _≤toll*(∑ D∈P.powerset,ticket P D*(Thin.keep (D0∪D)*
    o.flipCharge X k (fun x T Y=>f x*(jointPay X r (D0∪D) T Y)^2)))
  simp_rw [← Mode.flip_charge_mul,← Mode.flip_charge_sum]
  rw [← Mode.flip_charge_mul]
  apply ho.flip_charge_mono
  intro x T Y hx hT hY
  have hnn : 0≤toll*(∑ D∈P.powerset,ticket P D*(Thin.keep (D0∪D)*(f x*(jointPay X r (D0∪D) T Y)^2))) :=
    mul_nonneg toll_pos.le (sum_nonneg fun D hD=>mul_nonneg (Thin57.ticket_nn _ _)
      (mul_nonneg (Thin.keep_nn (fun p hp=>(mem_union.mp hp).elim (h0 p)
        (fun hp=>hP p (mem_powerset.mp hD hp)))) (mul_nonneg (hf x) (sq_nonneg _))))
  by_cases hprime : T.Prime
  · rw [if_pos hprime]
    by_cases hzero : part (Real.log X) T*g (part (Real.log X) T::x)=0
    · rw [hzero,zero_mul]; exact hnn
    by_cases hi : sliceIndicator d ((99/100)*t) ((201/100)*t) (parts (Real.log X) Y)=0
    · rw [hi,mul_zero]; exact hnn
    have hI : sliceIndicator d ((99/100)*t) ((201/100)*t) (parts (Real.log X) Y)=1 := by
      unfold sliceIndicator at *; split <;> simp_all
    rw [hI,mul_one]
    obtain ⟨hrT,hf'⟩ := hhead x T hx hT hprime hzero
    obtain ⟨hS,hcard⟩ := slice_condition hY hlog hd ht hi
    obtain ⟨hkeepS,heuler⟩ := hbudget _ hS hcard
    have hh := dynamic_cover hr hr' hX hprime hrT hY.primes_mem hP h0 hdis hS hcard hkeep hkeepS heuler
    refine hf'.trans ?_
    have he := mul_le_mul_of_nonneg_right hh (hf x)
    rw [one_mul] at he
    refine he.trans_eq ?_
    rw [mul_assoc,sum_mul,mul_sum,mul_sum]
    apply sum_congr rfl
    intro D _
    ring
  · rw [if_neg hprime,zero_mul]
    exact hnn

#print axioms mask_budget_eventual
#print axioms actual_slice_cover
end EHReflect.Resolution.Triangle224
