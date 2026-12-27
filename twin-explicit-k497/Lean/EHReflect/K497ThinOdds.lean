import EHReflect.ThinRanks
import Mathlib.Data.Complex.ExponentialBounds

/-! Exact finite Bernoulli law with an Euler factor for each removed prime. -/
noncomputable section
namespace EHReflect.Resolution.K497Thin
open Short Finset Thin

variable {P S : Finset ℕ}

def odds : ℝ := 1/69
def heat : ℝ := 1/70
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

theorem euler_union (hP : Primes P) :
    1-heat*(∑ p ∈ P, 1/(p:ℝ)) ≤ ∏ p ∈ P, (1-heat/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have h := ih (fun _ h => hP _ (mem_insert_of_mem h))
    have h₀ : 0 ≤ heat/(p:ℝ) := by have := heat_pos; positivity
    have h₁ : 0 ≤ 1-heat/(p:ℝ) := by
      have ht := div_le_div_of_nonneg_right (by norm_num [heat] : heat ≤ 1) (Nat.cast_nonneg p)
      linarith only [ht,euler_lower hp]
    have h₂ : 0 ≤ heat*(∑ q ∈ P, 1/(q:ℝ)) := by have := heat_pos; positivity
    rw [prod_insert hn,sum_insert hn]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h h₁)
    simp only [div_eq_mul_inv] at h₀ h₂ ⊢
    linarith only [mul_nonneg h₀ h₂]

theorem exp_lower {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/21) :
    Real.exp (-(21/20)*x) ≤ 1-x := by
  have h := Real.add_one_le_exp ((21/20)*x)
  rw [show -(21/20)*x = -((21/20)*x) by ring, Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  have ht : (1-x)*(1+ (21/20)*x) ≥ 1 := by
    nlinarith only [mul_nonneg hx (show 0 ≤ 1/21-x by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ 1-x by linarith),ht]

theorem euler_exp (hP : Primes P) :
    Real.exp (-(21/20)*heat*(∑ p∈P, 1/(p:ℝ))) ≤ ∏ p∈P,(1-heat/(p:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hn ih =>
    have hp := hP p (mem_insert_self _ _)
    have h := ih (fun _ h => hP _ (mem_insert_of_mem h))
    have hx : 0 ≤ heat/(p:ℝ) := by have := heat_pos; positivity
    have hx' : heat/(p:ℝ) ≤ 1/21 := by
      have ht := div_le_div_of_nonneg_right (by norm_num [heat] : heat ≤ 1/21) (Nat.cast_nonneg p)
      have hp2 : 1≤(p:ℝ) := by exact_mod_cast hp.one_lt.le
      exact ht.trans ((div_le_self (by norm_num : (0:ℝ)≤1/21)) hp2)
    rw [sum_insert hn,prod_insert hn]
    rw [show -(21/20)*heat*(1/(p:ℝ)+∑ p∈P,1/(p:ℝ)) =
       -(21/20)*(heat/(p:ℝ)) + -(21/20)*heat*(∑ p∈P,1/(p:ℝ)) by ring,Real.exp_add]
    exact mul_le_mul (exp_lower hx hx') h (Real.exp_pos _).le (by linarith)

theorem toll_floor : (1:ℝ)/22 ≤ Real.exp (-3) := by
  have h := Real.exp_one_lt_d9
  rw [Real.exp_neg]
  rw [← one_div]
  apply one_div_le_one_div_of_le (Real.exp_pos _)
  rw [show (3:ℝ)=((3:ℕ):ℝ)*1 by ring,Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le h.le 3).trans (by norm_num)

theorem fee_floor (hP : Primes P) (hs : S ⊆ P) (hr : S.card = 3)
    (hu : (∑ p ∈ P, 1/(p:ℝ)) ≤ 200) (hl : ∀ p∈P,1000≤p) :
    1/(8000000:ℝ) ≤ Short.above P (fee P) S := by
  have h₁ : (999/1000:ℝ)^3 ≤ keep S := by
    rw [← hr,← prod_const]
    exact prod_le_prod (fun _ _ => by norm_num) fun p hp => by
      have hp' : (1000:ℝ)≤p := by exact_mod_cast hl p (hs hp)
      have ht := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1000) hp'
      linarith
  have h₂ : (1:ℝ)/22 ≤ ∏ p ∈ P \ S, (1-heat/(p:ℝ)) := by
    refine toll_floor.trans (le_trans (Real.exp_le_exp.mpr ?_) (euler_exp
      (fun _ h => hP _ (mem_sdiff.mp h).1)))
    have ht := (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℝ))
      (sdiff_subset (s:=P) (t:=S)) (by intros;positivity)).trans hu
    unfold heat
    linarith only [ht]
  rw [fee_split hs,hr]
  refine le_trans ?_ (mul_le_mul (mul_le_mul_of_nonneg_left h₁
    (by have := heat_pos; positivity : 0 ≤ heat^3)) h₂ (by norm_num)
    (mul_nonneg (by have := heat_pos; positivity) (keep_nn (fun _ h => hP _ (hs h)))))
  norm_num [heat]

#print axioms fee_split
#print axioms fee_floor
end EHReflect.Resolution.K497Thin
