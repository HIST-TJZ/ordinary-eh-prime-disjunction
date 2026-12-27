import EHReflect.HeadMajor

/-! Positive sums with an ordered prefix at the real reflection board.
All future comparisons take place on actual residual integers. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Limit

structure ResidualInt (X T : ℕ) : Prop where
  sq : Squarefree T
  primes_mem : T.primeFactors ⊆ primes X

variable {X k Y T Z : ℕ} {l : List ℕ} {o : Mode}

theorem RealColumn.residual (h : RealColumn X Y) : ResidualInt X Y := ⟨h.sq,h.primes_mem⟩

theorem ResidualInt.div {p : ℕ} (h : ResidualInt X Y) (hd : p ∣ Y) : ResidualInt X (Y/p) := by
  refine ⟨h.sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hd),?_⟩
  rw [Opened.leftover h.sq hd]
  exact fun _ hp => h.primes_mem (mem_sdiff.mp hp).1

abbrev Payoff := Parts → ℕ → ℕ → ℝ

def Mode.charge (o : Mode) (X k : ℕ) (F : Payoff) :=
  o.count (board X) fun Y Z => prefixSum (Real.log X) k Y fun x T => F x T Z

theorem Mode.Allowed.charge_mono (ho : o.Allowed) {F G : Payoff}
    (h : ∀ x T Z, PrefixRoom X k x T → ResidualInt X T → RealColumn X Z →
      F x T Z ≤ G x T Z) :
    o.charge X k F ≤ o.charge X k G := by
  apply ho.count_mono
  intro Y Z hy hz
  rw [prefix_words hy.sq,prefix_words hy.sq]
  apply sum_le_sum
  intro l hl
  exact mul_le_mul_of_nonneg_left
    (h _ _ _ (hy.room hl) (hy.residual.div (selection_dvd hy.sq.ne_zero hl)) hz)
    (digits_prod _ _).le

theorem Mode.charge_add (o : Mode) (X k : ℕ) (F G : Payoff) :
    o.charge X k (fun x T Z => F x T Z + G x T Z) = o.charge X k F + o.charge X k G := by
  simp only [charge,prefix_add,count_add]

theorem Mode.charge_mul (o : Mode) (X k : ℕ) (c : ℝ) (F : Payoff) :
    o.charge X k (fun x T Z => c * F x T Z) = c * o.charge X k F := by
  simp only [charge,count,prefixSum,mul_sum]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro l _
  ring

theorem Mode.charge_empty (o : Mode) (X : ℕ) (F : Payoff) :
    o.charge X 0 F = o.count (board X) (F []) := by
  apply count_congr
  intro Y Z hy _ _
  rw [prefix_words hy]
  simp [selections,words,sum_filter,digits]

theorem Test.as_charge (J : Test) (o : Mode) (X k : ℕ) (K : Finset ℕ) :
    J.observed o X k K = o.charge X k (J.residual (Real.log X) K) := rfl

theorem Test.plain_charge (o : Mode) (X k : ℕ) (f : Parts → ℝ) (R S : Parts → Lane) :
    (plain f R S).observed o X k {1} = o.charge X k fun x T Z =>
      f x * ((R x).actual (Real.log X) T * (S x).actual (Real.log X) Z) := by
  rw [observed,Mode.charge]
  apply congrArg (o.count (board X))
  funext Y Z
  exact plain_actual _ _ _ _ _ _ _

theorem Mode.charge_right (o : Mode) (X k : ℕ) (F : Parts → ℕ → ℝ) (G : ℕ → ℝ) :
    o.charge X k (fun x T Z => F x T * G Z) =
    o.count (board X) (fun Y Z => prefixSum (Real.log X) k Y F * G Z) := by
  simp only [charge,prefixSum,sum_mul,mul_assoc]

#print axioms Mode.Allowed.charge_mono
#print axioms Test.plain_charge
end EHReflect.Arithmetic
