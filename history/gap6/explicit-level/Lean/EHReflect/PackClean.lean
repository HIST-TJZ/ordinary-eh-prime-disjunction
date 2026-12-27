import EHReflect.ExceptionalPrimes

/-! Removing all within-prefix repetitions, cross-block collisions,
and exceptional primes in the product model. -/
noncomputable section
namespace EHReflect.Arithmetic.Pack
open Short Finset Classical

variable {α : Type*} {P : Pack α} {o : Mode} {X m j : ℕ} {B M : ℝ}

def safe (P : Pack α) (X m : ℕ) (i : α) := P.ok i ∧ P.supp i ⊆ eligible X m
def live (P : Pack α) (X m : ℕ) := P.idx.filter (P.safe X m)
def dropCost (X : ℕ) (B : ℝ) := (1+5*logOne X) * B * (1/pre X)

theorem live_mem {i : α} : i ∈ P.live X m ↔ i ∈ P.idx ∧ P.ok i ∧ P.supp i ⊆ eligible X m :=
  mem_filter

theorem dropRapid {f : Scale} (h : Slow f) : Rapid (fun X => dropCost X (f X)) :=
  (((Slow.constant 1).plus ((Slow.constant 5).mul Slow.log)).mul h).times Rapid.preInv

theorem drop_nn (X : ℕ) (h : 0 ≤ B) : 0 ≤ dropCost X B := by
  have := logOne_pos X
  unfold dropCost
  positivity

theorem Bound.drop (g : P.Bound X B) (v : P.Valid X j) (h : o.Band X m) :
    (∑ i ∈ P.idx, if P.safe X m i then 0 else P.wt i) ≤ dropCost X B := by
  have he := g.avoid (show exceptional X m ⊆ primes X from filter_subset _ _)
  have hb : ((exceptional X m).card:ℝ) ≤ 5*logOne X :=
    h.exceptional_card.trans (by unfold logOne; linarith)
  have hh := he.trans (mul_le_mul_of_nonneg_right hb (mul_nonneg g.nonneg (by positivity)))
  refine le_trans ?_ ((add_le_add g.bad hh).trans (le_of_eq (by unfold dropCost; ring)))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i hi
  have hn := g.nn i hi
  simp only [safe,eligible_iff (v.supports i hi)]
  split_ifs <;> first | linarith only [hn] | tauto

def forecast (P : Pack α) (a : α → ℝ) := ∑ i ∈ P.idx, a i * P.wt i

theorem Bound.restrict (g : P.Bound X B) (v : P.Valid X j) (h : o.Band X m)
    (hn : 0 ≤ M) {a : α → ℝ} (ha : ∀ i ∈ P.idx, |a i| ≤ M) :
    |(∑ i ∈ P.live X m, a i * (1/Short.val (P.supp i))) - P.forecast a| ≤
       M * dropCost X B := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.drop v h) hn)
  rw [live,sum_filter,forecast,← sum_sub_distrib,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i hi
  by_cases hs : P.safe X m i
  · rw [if_pos hs,if_pos hs,v.exactWt _ hi hs.1,sub_self,abs_zero,mul_zero]
  rw [if_neg hs,if_neg hs,zero_sub,abs_neg,abs_mul,abs_of_nonneg (g.nn _ hi)]
  exact mul_le_mul_of_nonneg_right (ha _ hi) (g.nn _ hi)

#print axioms Bound.restrict
end EHReflect.Arithmetic.Pack
