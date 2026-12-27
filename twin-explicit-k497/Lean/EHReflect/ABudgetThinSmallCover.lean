import EHReflect.ABudgetThinSmallOdds
noncomputable section
namespace EHReflect.Resolution.ThinSmall
open Short Finset Arithmetic Limit Filter Topology Thin

variable {X Y n : ℕ} {b d η : ℝ} {g : Parts → ℝ}

def toll : ℝ := 2^43

theorem toll_pos : 0 < toll := by norm_num [toll]

theorem eligible_primes (X : ℕ) (d : ℝ) : Primes (eligibleSet X d) :=
  primes_mono (prime_large _ _) (eligible_sub _ _)

theorem eligible_mass_small (hl : 0<Real.log X) {n : ℕ} (hn : n≤1023)
    (hb : Four.dy n≤b) : ∑ p∈eligibleSet X b, 1/(p:ℝ)≤4096 := by
  have hv := many_bands hl (eligible_sub X b) n fun _ h => hb.trans (mem_filter.mp h).2
  exact hv.trans (by linarith only [show (n:ℝ)≤1023 by exact_mod_cast hn])

theorem cover (hl : 0 < Real.log X) (hY : RealColumn X Y) (b : ℝ)
    (hn : n ≤ 1023) (hd : Four.dy n ≤ d) (hd' : d ≤ 1) :
    indicator3 d (parts (Real.log X) Y) ≤ toll *
      ∑ D ∈ (eligibleSet X d).powerset,
        fee (eligibleSet X d) D * (lane X b D).actual (Real.log X) Y := by
  let G := eligibleSet X d
  have hG := eligible_primes X d
  have h₀ (D : Finset ℕ) (hD : D ∈ G.powerset) :
      0 ≤ fee G D * (lane X b D).actual (Real.log X) Y :=
    mul_nonneg (fee_nn _ (primes_mono hG (mem_powerset.mp hD))) (sq_nonneg _)
  rw [indicator3]
  split
  · rename_i h
    obtain ⟨hr,hs⟩ := h
    rw [prime_parts_length] at hr
    have hy : Y.primeFactors ⊆ G := by
      intro p hp
      refine mem_filter.mpr ⟨hY.primes_mem hp,?_⟩
      exact (least_ge hd').mp hs _ (List.mem_map.mpr ⟨p,mem_toList.mpr hp,rfl⟩)
    apply (div_le_iff₀' toll_pos).mp
    refine (fee_floor hG hy hr (eligible_mass_small hl hn hd)).trans ?_
    apply sum_le_sum
    intro D hD
    split
    · rename_i he
      have hd₀ := Subset.trans (mem_powerset.mp hD) (eligible_sub X d)
      rw [lane,Lane.actual,mask_unit (prime_large _ _) hl b hd₀ he,one_pow,mul_one]
    · exact h₀ D hD
  · exact mul_nonneg toll_pos.le (sum_nonneg h₀)

theorem cover_row (s : Bool) (hb : 0 < b) (hη : 0 < η)
    (hc : Continuous g) (hp : ∀ t, 0 ≤ g t) (hh : Away b g) (k : ℕ)
    (hn : n ≤ 1023) (hd : Four.dy n ≤ d) (hd' : d ≤ 1) :
    ∀ᶠ X in atTop, (scopedRow d ((board X).front s)).eval (marked last first b k g) ≤
      toll * ∑ D ∈ (eligibleSet X d).powerset, fee (eligibleSet X d) D *
        (bill X b η g D).flipObserved (.direct s) X k {1} := by
  filter_upwards [prefix_cont k hc hη,log_gap_zero.eventually
    (gt_mem_nhds hb),window_eventual] with X hf hX hw
  let o := Mode.direct s
  let G := eligibleSet X d
  let f := fun (x : Parts) (T : ℕ) =>
    if T.Prime then part (Real.log X) T * g (part (Real.log X) T :: x) else 0
  let H := fun D (x : Parts) (T Y : ℕ) =>
    headPay b η g x * ((headShield x).actual (Real.log X) T * (lane X b D).actual (Real.log X) Y)
  have he : ∀ D, (bill X b η g D).flipObserved o X k {1} = o.flipCharge X k (H D) :=
    fun D => Test.flip_plain_charge _ _ _ _ _ _
  have hz : o.Allowed := by trivial
  rw [scoped_count,board_L,← Mode.flip_charge_right o X k f (fun Y => indicator3 d (parts (Real.log X) Y))]
  change _ ≤ toll * ∑ D ∈ G.powerset, fee G D * (bill X b η g D).flipObserved o X k {1}
  simp_rw [he]
  have hx : ∀ D, fee G D * o.flipCharge X k (H D) =
      o.flipCharge X k (fun x T Y => fee G D * H D x T Y) :=
    fun D => (o.flip_charge_mul X k _ _).symm
  simp_rw [hx]
  rw [← Mode.flip_charge_sum o X k G.powerset (fun D x T Y => fee G D * H D x T Y),
    ← Mode.flip_charge_mul]
  apply hz.flip_charge_mono
  intro x T Y ht _ hy
  have hi := head_dominates hp hη hb hh ht hX.le (hf _ _ ht)
  have hh₀ : 0 ≤ headPay b η g x * (headShield x).actual (Real.log X) T :=
    mul_nonneg (headPay_nn hp hη hb x) (sq_nonneg _)
  refine (mul_le_mul hi (cover hw.log_pos hy b hn hd hd') (indicator3_nn _ _) hh₀).trans_eq ?_
  rw [mul_left_comm _ toll,mul_sum]
  congr 1
  apply sum_congr rfl
  intro D _
  unfold H
  ring

#print axioms toll_pos
#print axioms eligible_primes
#print axioms cover
#print axioms cover_row

end EHReflect.Resolution.ThinSmall
