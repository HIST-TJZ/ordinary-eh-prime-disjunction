import EHReflect.TriangleBoard224
noncomputable section
namespace EHReflect.Resolution.Thin57
open Short Finset Thin

variable {P S : Finset ℕ}

def odds : ℝ := 1/56
def heat : ℝ := 1/57
def ticket (P S : Finset ℕ) := odds^S.card / (odds+1)^P.card
def fee (P S : Finset ℕ) := ticket P S * keep S

theorem odds_pos : 0 < odds := by norm_num [odds]
theorem heat_pos : 0 < heat := by norm_num [heat]
theorem ticket_nn (P S : Finset ℕ) : 0 ≤ ticket P S := by
  have := odds_pos
  unfold ticket
  positivity

theorem ticket_sum (P : Finset ℕ) : ∑ D ∈ P.powerset, ticket P D = 1 := by
  have := odds_pos
  have he := prod_add_one (f:=fun (_ : ℕ) => odds) P
  simp only [prod_const] at he
  rw [show (∑ D ∈ P.powerset, ticket P D) =
    (∑ D ∈ P.powerset, odds^D.card)/(odds+1)^P.card from (Finset.sum_div _ _ _).symm,
    ← he,div_self (by positivity)]

theorem fee_nn (P : Finset ℕ) (hS : Primes S) : 0 ≤ fee P S :=
  mul_nonneg (ticket_nn _ _) (keep_nn hS)

theorem fee_le (P : Finset ℕ) (hS : Primes S) : fee P S ≤ ticket P S := by
  apply mul_le_of_le_one_right (ticket_nn _ _)
  exact prod_le_one (fun _ hp => (by norm_num : (0:ℝ) ≤ 1/2).trans (euler_lower (hS _ hp)))
    (fun _ _ => sub_le_self _ (by positivity))

theorem fee_split (hs : S ⊆ P) : Short.above P (fee P) S =
    heat^S.card * keep S * ∏ p ∈ P \ S, (1-heat/(p:ℝ)) := by
  let f := fun p : ℕ => odds * (1-1/(p:ℝ))
  have ho := odds_pos
  have he : ∀ p : ℕ, 1-heat/(p:ℝ) = (f p+1)/(odds+1) := by
    intro p
    unfold f odds heat
    ring
  have hc : P.card = S.card + (P \ S).card := by
    rw [add_comm,card_sdiff_add_card_eq_card hs]
  rw [subset_above hs]
  simp_rw [he]
  rw [prod_div_distrib,prod_const,prod_add_one,Finset.sum_div,mul_sum]
  apply sum_congr rfl
  intro D hD
  have hd : Disjoint S D :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (mem_powerset.mp hD hb)).2 ha
  have hh : heat = odds/(odds+1) := by norm_num [heat,odds]
  unfold f
  rw [fee,ticket,keep,keep,prod_union hd,card_union_of_disjoint hd,
    prod_mul_distrib,prod_const,hc,pow_add,pow_add,hh,div_pow]
  ring


def toll : ℝ := (25/12)*(11/4)*57/(999/1000)
theorem toll_pos : 0<toll := by norm_num [toll]

theorem deterministic_fee_floor {P S D0 : Finset ℕ} (hP : Primes P) (h0 : Primes D0)
    (hd : Disjoint D0 P) (hs : S⊆P) (hcard : S.card≤1)
    (hkeep0 : 12/25≤keep D0) (hkeepS : 999/1000≤keep S)
    (heuler : 4/11≤(∏ p∈P\S,(1-heat/(p:ℝ)))) :
    1/toll ≤ ∑ D∈P.powerset, if S⊆D then ticket P D*keep (D0∪D) else 0 := by
  have hsplit : (∑ D∈P.powerset,if S⊆D then ticket P D*keep (D0∪D) else 0)=
      keep D0*Short.above P (fee P) S := by
    rw [Short.above,mul_sum]
    apply sum_congr rfl
    intro D hD
    split
    · rw [fee,keep,keep,keep,prod_union (hd.mono_right (mem_powerset.mp hD))]
      ring
    · rw [mul_zero]
  rw [hsplit,fee_split hs]
  have hc : heat≤heat^S.card := by
    have h := (Nat.lt_succ_iff.mp (show S.card<2 by omega))
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h|h
    · rw [h,pow_zero]
      norm_num [heat]
    · rw [h,pow_one]
  have h1 := mul_le_mul hc hkeepS (by norm_num [heat]) ((by norm_num [heat] : 0≤heat).trans hc)
  have h2 := mul_le_mul h1 heuler (by norm_num [heat]) (mul_nonneg (pow_nonneg heat_pos.le _) (by linarith))
  have h3 := mul_le_mul hkeep0 h2 (by norm_num [heat]) (by linarith)
  exact (by norm_num [toll,heat] : 1/toll=(12/25)*(heat*(999/1000)*(4/11))).le.trans h3

#print axioms deterministic_fee_floor
end EHReflect.Resolution.Thin57
