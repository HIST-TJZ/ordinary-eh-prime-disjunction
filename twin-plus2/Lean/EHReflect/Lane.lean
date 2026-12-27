import EHReflect.Opened
import EHReflect.Normalized

/-! A signed single divisor weight or its square. The measure used
on a pair of divisor variables involves the union, not their product. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack

inductive Lane
  | linear (F : ℝ → ℝ)
  | squared (F : ℝ → ℝ)

namespace Lane

def actual : Lane → ℝ → ℕ → ℝ
  | linear F, L, Y => sieve L F Y
  | squared F, L, Y => sieve L F Y ^ 2

def kernel : Lane → ℕ → ℝ
  | linear F, X => raw (Real.log X) (primes X) F 0
  | squared F, X => squareKernel (Real.log X) (primes X) F

def piece (F : ℝ → ℝ) (L : ℝ) (A : Finset ℕ) :=
  (-1:ℝ)^A.card * F (part L (Short.val A))

def term : Lane → ℝ → Slots → ℝ
  | linear F, L, z => if z.2 = ∅ then piece F L z.1 else 0
  | squared F, L, z => piece F L z.1 * piece F L z.2

def pairs (P : Finset ℕ) := P.powerset ×ˢ P.powerset

theorem actual_sum (R : Lane) (L : ℝ) (Y : ℕ) :
    R.actual L Y = ∑ z ∈ pairs Y.primeFactors, R.term L z := by
  rw [pairs,sum_product]
  cases R with
  | linear F =>
    rw [actual,sieve_expansion]
    simp only [term,sum_ite_eq',mem_powerset,empty_subset,if_true]
    rfl
  | squared F =>
    rw [actual,sieve_expansion,sq,sum_mul_sum]
    rfl

theorem kernel_sum (R : Lane) (X : ℕ) :
    R.kernel X = ∑ z ∈ (slots X).idx, R.term (Real.log X) z * (slots X).wt z := by
  simp only [slots,sum_product]
  cases R with
  | linear F =>
    rw [kernel,raw]
    apply sum_congr rfl
    intro A _
    simp only [term,ite_mul,zero_mul,sum_ite_eq',mem_powerset,empty_subset,if_true,
      union_empty,Pack.inverse,piece,coeff,zero_add]
    ring
  | squared F =>
    rw [kernel,squareKernel]
    apply sum_congr rfl
    intro A _
    apply sum_congr rfl
    intro B _
    rw [term,piece,piece,Pack.inverse]
    ring

theorem squared_scaled (X : ℕ) (b : ℝ) (F : ℝ → ℝ) :
    factor X * (squared (fun t => F (t/b))).kernel X = paired X b F := by
  rw [kernel,paired,squareKernel,squareKernel]
  have he (n : ℕ) : part (Real.log X) n / b = part (b*Real.log X) n := by
    rw [part,part,div_div, mul_comm b]
  simp_rw [he]

#print axioms actual_sum
#print axioms kernel_sum
end Lane
end EHReflect.Arithmetic
