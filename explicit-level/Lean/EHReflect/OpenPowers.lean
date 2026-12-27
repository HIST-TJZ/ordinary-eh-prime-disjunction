import EHReflect.OpenCounts
import EHReflect.Residual

/-! Both finite power rows opened over genuine primes in the prefix.
The terminal column is a single exact polynomial divisor difference. -/
noncomputable section
namespace EHReflect.Arithmetic.Mode
open Limit Moments

variable {o : Mode}

def moment (o : Mode) (D : Board) (b : ℝ) (k j : ℕ) (f : Parts → ℝ) :=
  o.count D fun Y Z => (prefixSum D.L k Y fun x T => f (topUp x) * completed D.L j T) *
    sieve D.L (sieveProfile b) Z ^ 2

theorem count_quad (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (quadRow o.a o.c b k f) = o.moment D b k 2 f := by
  rw [quadRow,Row.add,count_marked ho,count_marked ho,← count_add,moment]
  apply count_congr
  intro Y Z hY _ hL
  rw [← add_mul,ranked_quad hY hL k f]

theorem count_cube (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (cubeRow o.a o.c b k f) = o.moment D b k 3 f := by
  rw [cubeRow,Row.add,Row.add,count_marked ho,count_marked ho,count_marked ho,
    ← count_add,← count_add,moment]
  apply count_congr
  intro Y Z hY _ hL
  rw [← add_mul,← add_mul,ranked_cube hY hL k f]

theorem count_prime (ho : o.Allowed) (D : Board) (b : ℝ) (k : ℕ) (f : Parts → ℝ) :
    (o.row D).eval (marked o.a o.c b k f) =
    o.count D fun Y Z =>
      (prefixSum D.L k Y fun x T =>
        if T.Prime then part D.L T * f (part D.L T :: x) else 0) *
      sieve D.L (sieveProfile b) Z ^ 2 := by
  rw [count_marked ho]
  apply count_congr
  intro Y Z hY _ hL
  rw [ranked_prime hY hL k f]

#print axioms count_quad
#print axioms count_cube
#print axioms count_prime
end EHReflect.Arithmetic.Mode
