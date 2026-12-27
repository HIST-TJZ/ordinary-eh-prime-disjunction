import EHReflect.SubsetSquare
import EHReflect.PrimeSets

/-! Exact evaluation of the two-slot square through shifted one-slot
kernels after removing the common divisor. -/
noncomputable section
namespace EHReflect.Short
open Finset

def squareKernel (v : ℝ) (P : Finset ℕ) (F : ℝ → ℝ) :=
  ∑ S ∈ P.powerset, ∑ T ∈ P.powerset,
    (-1:ℝ)^S.card * (-1:ℝ)^T.card / val (S ∪ T) *
    F (part v (val S)) * F (part v (val T))

def atom (v : ℝ) (F : ℝ → ℝ) (S : Finset ℕ) := coeff S * F (part v (val S))

def diagTerm (v : ℝ) (P : Finset ℕ) (F : ℝ → ℝ) (U : Finset ℕ) :=
  tot U * (coeff U * raw v (P \ U) F (part v (val U)))^2

variable {P S T U : Finset ℕ}

theorem val_union (h : Disjoint S T) : val (S ∪ T) = val S * val T := prod_union h

theorem coeff_union (h : Disjoint S T) : coeff (S ∪ T) = coeff S * coeff T := by
  rw [coeff,coeff,coeff,val_union h,Nat.cast_mul,card_union_of_disjoint h,pow_add,div_mul_div_comm]

theorem overlap (hs : Primes S) (T : Finset ℕ) :
    (-1:ℝ)^S.card * (-1:ℝ)^T.card / val (S ∪ T) = coeff S * coeff T * val (S ∩ T) := by
  have hp : 0 < val (S ∩ T) := val_pos fun _ h => hs _ (mem_inter.mp h).1
  have hu : val (S ∪ T) * val (S ∩ T) = val S * val T := prod_union_inter
  rw [coeff,coeff,div_mul_div_comm,← Nat.cast_mul,← hu,Nat.cast_mul,← div_div]
  exact (div_mul_cancel₀ _ (by exact_mod_cast hp.ne' : (val (S ∩ T):ℝ) ≠ 0)).symm

theorem atom_sum (hp : Primes P) (hu : U ⊆ P) (v : ℝ) (F : ℝ → ℝ) :
    above P (atom v F) U = coeff U * raw v (P \ U) F (part v (val U)) := by
  rw [subset_above hu,raw,mul_sum]
  apply sum_congr rfl
  intro V hV
  have hv := mem_powerset.mp hV
  have hd : Disjoint U V :=
    disjoint_left.mpr fun _ ha hb => (mem_sdiff.mp (hv hb)).2 ha
  have hx : 0 < val U := val_pos fun _ h => hp _ (hu h)
  have hy : 0 < val V := val_pos fun _ h => hp _ (mem_sdiff.mp (hv h)).1
  rw [atom,coeff_union hd,val_union hd,part_mul v hx hy,mul_assoc]

theorem square_diag (hp : Primes P) (v : ℝ) (F : ℝ → ℝ) :
    squareKernel v P F = ∑ U ∈ P.powerset, diagTerm v P F U := by
  refine Eq.trans ?_ ((diagonal P (atom v F)).trans ?_)
  · apply sum_congr rfl
    intro S hS
    apply sum_congr rfl
    intro T _
    have hs : Primes S := fun _ h => hp _ (mem_powerset.mp hS h)
    rw [overlap hs T,atom,atom]
    ring
  · apply sum_congr rfl
    intro U hU
    rw [atom_sum hp (mem_powerset.mp hU)]
    rfl

theorem square_nn (hp : Primes P) (v : ℝ) (F : ℝ → ℝ) : 0 ≤ squareKernel v P F := by
  rw [square_diag hp]
  exact sum_nonneg fun U hU => mul_nonneg (tot_nn (fun _ h => hp _ (mem_powerset.mp hU h)))
    (sq_nonneg _)

#print axioms square_diag
#print axioms square_nn
end EHReflect.Short
