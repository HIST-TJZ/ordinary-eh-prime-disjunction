import EHReflect.Factors
import EHReflect.DivisorBounds

/-! Real-variable finite kernels. One may delete any specified subset
of the large primes. The identities hold before taking limits. -/
noncomputable section
namespace EHReflect.Short
open Finset

abbrev Primes (P : Finset ℕ) := ∀ p ∈ P, Nat.Prime p
def val (S : Finset ℕ) : ℕ := ∏ p ∈ S, p
def coeff (S : Finset ℕ) : ℝ := (-1:ℝ)^S.card / val S
def raw (v : ℝ) (P : Finset ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ S ∈ P.powerset, coeff S * F (x+part v (val S))
def avoid (X : ℕ) (P : Finset ℕ) :=
  (Icc 1 X).filter fun n => ∀ p ∈ P, ¬ p ∣ n
def harm (v : ℝ) (X : ℕ) (P : Finset ℕ) (F : ℝ → ℝ) (x : ℝ) :=
  ∑ n ∈ avoid X P, F (x+part v n) / n
def Ends (F : ℝ → ℝ) := ∀ x, 1 ≤ x → F x = 0

variable {X n m p : ℕ} {P S : Finset ℕ} {v : ℝ}

theorem avoid_mem : n ∈ avoid X P ↔ (1 ≤ n ∧ n ≤ X) ∧ ∀ p ∈ P, ¬ p ∣ n := by
  rw [avoid,mem_filter,mem_Icc]

@[simp] theorem avoid_empty (X : ℕ) : avoid X ∅ = Icc 1 X := by simp [avoid]

theorem val_pos (h : Primes S) : 0 < val S := prod_pos fun _ hp => (h _ hp).pos

theorem val_factors (h : Primes S) : (val S).primeFactors = S := Nat.primeFactors_prod h

theorem val_inj (h : Primes P) : Set.InjOn val P.powerset := by
  intro a ha b hb e
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  exact (val_factors (S:=a) (fun _ hp => h _ (ha' hp))).symm.trans
    ((congrArg Nat.primeFactors e).trans (val_factors (S:=b) fun _ hp => h _ (hb' hp)))

theorem coeff_abs (S : Finset ℕ) : |coeff S| = 1 / (val S:ℝ) := by
  simp [coeff,abs_div,abs_pow]

@[simp] theorem part_one (v : ℝ) : part v 1 = 0 := by simp [part]

theorem part_nn (hv : 0 < v) (n : ℕ) : 0 ≤ part v n :=
  div_nonneg (Real.log_natCast_nonneg _) hv.le

theorem part_mul (v : ℝ) (hn : 0 < n) (hm : 0 < m) :
    part v (n*m) = part v n + part v m := by
  rw [part,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),add_div]
  rfl

theorem part_big (hv : 0 < v) (hX : v ≤ Real.log X) (h : X ≤ n) : 1 ≤ part v n := by
  have hx : (0:ℝ) < X := zero_lt_one.trans ((Real.log_pos_iff (Nat.cast_nonneg X)).mp
    (hv.trans_le hX))
  exact (one_le_div hv).mpr (hX.trans (Real.log_le_log hx (by exact_mod_cast h)))

@[simp] theorem raw_empty (v : ℝ) (F : ℝ → ℝ) (x : ℝ) : raw v ∅ F x = F x := by
  simp [raw,coeff,val]

theorem raw_insert (hP : Primes P) (hp : p.Prime) (he : p ∉ P)
    (v : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    raw v (insert p P) F x = raw v P F x - raw v P F (x + part v p) / p := by
  rw [raw,sum_powerset_insert he,raw,raw,Finset.sum_div,sub_eq_add_neg,← sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro S hS
  have ha := mem_powerset.mp hS
  have hn : p ∉ S := fun h => he (ha h)
  have ht : 0 < val S := val_pos fun _ h => hP _ (ha h)
  rw [coeff,coeff,card_insert_of_not_mem hn,pow_succ,
    show val (insert p S) = p*val S from prod_insert hn,part_mul v hp.pos ht,
    Nat.cast_mul,← add_assoc]
  ring

#print axioms raw_insert
end EHReflect.Short
