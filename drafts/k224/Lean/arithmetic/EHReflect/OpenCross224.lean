import EHReflect.LaneExt224
import EHReflect.Prefix

/-! A prefix test, at most one extra prime, and two divisor weights.
Both the original test and its product-model value are specified. -/
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack Opened Classical

structure Test224 where
  side : Bool
  weight : Parts → ℕ → ℝ
  left : Parts → ℕ → Lane224
  right : Parts → ℕ → Lane224

namespace Test224

def useY (J : Test224) (p : ℕ) := if J.side then p else 1
def useZ (J : Test224) (p : ℕ) := if J.side then 1 else p

def residual (J : Test224) (L : ℝ) (K : Finset ℕ) (x : Parts) (T Z : ℕ) :=
  ∑ p ∈ K, if J.useY p ∣ T ∧ J.useZ p ∣ Z then
    J.weight x p * ((J.left x p).actual L (T/J.useY p) *
      (J.right x p).actual L (Z/J.useZ p)) else 0

def actual (J : Test224) (X k : ℕ) (K : Finset ℕ) (Y Z : ℕ) :=
  prefixSum (Real.log X) k Y fun x T => J.residual (Real.log X) K x T Z

def coeff (J : Test224) (X : ℕ) (z : Data) :=
  let x := digits (Real.log X) z.1
  let p := z.2.1
  x.prod * J.weight x p * ((J.left x p).term (Real.log X) z.2.2.1 *
    (J.right x p).term (Real.log X) z.2.2.2)

def main (J : Test224) (X k : ℕ) (K : Finset ℕ) :=
  ∑ l ∈ words (primes X) k,
    let x := digits (Real.log X) l
    seqWt l * x.prod * ∑ p ∈ K, (1/(p:ℝ)) * J.weight x p *
      ((J.left x p).kernel X * (J.right x p).kernel X)

def opened (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :=
  (expansion X k K).dispatch (firstSet J.side) (lastSet J.side) o X m (J.coeff X)

def indexSum (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) (n : ℕ) :=
  ∑ z ∈ (expansion X k K).live X m,
    J.coeff X z * o.event X n (firstSet J.side z) (lastSet J.side z)

theorem forecast (J : Test224) (X k : ℕ) (K : Finset ℕ) :
    (expansion X k K).forecast (J.coeff X) = J.main X k K := by
  simp only [Pack.forecast,expansion,times,forward,point,sum_product,main]
  apply sum_congr rfl
  intro l _
  rw [mul_sum]
  apply sum_congr rfl
  intro p _
  rw [Lane224.kernel_sum,Lane224.kernel_sum,sum_mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro A _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro C _
  simp only [coeff]
  ring

theorem opened_eq (J : Test224) (o : Mode) (X m k : ℕ) (K : Finset ℕ) :
    J.opened o X m k K =
    o.primeSum X m (fun n => if passSmall X n then J.indexSum o X m k K n else 0) := by
  classical
  unfold opened dispatch Mode.screened Mode.primeSum indexSum
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  split
  · rw [mul_sum]
    apply sum_congr rfl
    intro z _
    ring
  · simp

#print axioms forecast
#print axioms opened_eq
end Test224
end EHReflect.Arithmetic
