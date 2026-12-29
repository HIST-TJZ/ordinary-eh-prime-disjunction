import EHReflect.CrossLane224
noncomputable section
namespace EHReflect.Arithmetic
open Short Finset Pack

inductive Lane224
  | old (R : Lane)
  | cross (F G : ℝ→ℝ)
namespace Lane224

def actual : Lane224→ℝ→ℕ→ℝ
  | old R => R.actual
  | cross F G => CrossLane224.actual F G

def kernel : Lane224→ℕ→ℝ
  | old R => R.kernel
  | cross F G => fun X => CrossLane224.kernel (Real.log X) (primes X) F G

def term : Lane224→ℝ→Slots→ℝ
  | old R => R.term
  | cross F G => CrossLane224.term F G

theorem actual_sum (R : Lane224) (L : ℝ) (Y : ℕ) :
    R.actual L Y=∑ z∈Lane.pairs Y.primeFactors,R.term L z := by
  cases R with
  | old R => exact Lane.actual_sum R L Y
  | cross F G => exact CrossLane224.actual_sum F G L Y

theorem kernel_sum (R : Lane224) (X : ℕ) :
    R.kernel X=∑ z∈(slots X).idx,R.term (Real.log X) z*(slots X).wt z := by
  cases R with
  | old R => exact Lane.kernel_sum R X
  | cross F G => exact CrossLane224.kernel_sum F G X

structure Controls (R : Lane224) (B b : ℝ) : Prop where
  nn : 0≤B
  bound : ∀ L,0<L → ∀ z : Slots, |R.term L z|≤B
  support : ∀ L,0<L → ∀ z : Slots, Primes (Opened.total z) → R.term L z≠0 →
    part L (Short.val (Opened.total z))≤b

theorem old_ctrl {R : Lane} {B b : ℝ} (h : R.Controls B b) : (old R).Controls B b :=
  ⟨h.nn,h.bound,h.support⟩

theorem cross_ctrl {F G : ℝ→ℝ} {B b : ℝ} (h : CrossLane224.Controls F G B b) :
    (cross F G).Controls B b := ⟨h.nn,h.bound,h.support⟩

#print axioms kernel_sum
end Lane224
end EHReflect.Arithmetic
